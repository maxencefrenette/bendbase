import Base
import ./fixed_target.bend as Check
import ./pending_edges.bend as J
import ./fixed_trial.bend as Direct
import ./fixed_board.bend as Fixed
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./capture_tables.bend as Lower
import ./sparse_index.bend as X
import ./three_man_sparse.bend as One
import ./three_man_layers.bend as T
import ./sparse_moves.bend as S
import ./four_man_sparse_edges.bend as E
import ./material_weight.bend as W
import ./zeroing_win.bend as Z
import ./single_move.bend as Trial
import ./officer_win.bend as O

# The array checker cannot afford an uncached recursive lookup in the
# middle of its move loop. Decline the certificate on an unknown reply.
def Answer() -> Data: Maybe<&2,L.WDL>

def Good(a: Answer, v: L.WDL) -> Data:
  match a:
    case None{}: Unit
    case Some{x}: {x == v : L.WDL}

def select(found: Bool, v: L.WDL) -> Answer:
  match found:
    case True{}: Some{v}
    case False{}: None{}

def value(+p: S.Child, row: Maybe<&2,T.Entry>) -> Answer:
  match row:
    case None{}: None{}
    case Some{T.Row{k,v}}: select(Check.equal(p,One.target(k)),v)

def officer(+c: Lower.Cache, +p: S.Child) -> Answer:
  value(p,Lower.find(c,One.child_key(p)))

def selected(+found: Bool, +p: S.Position, +v: L.WDL) ->
    Good(select(found,v),Lower.resolve(found,p,v)):
  match found:
    case True{}: {==}
    case False{}: Unit{}

def known(+p: S.Child, +row: Maybe<&2,T.Entry>) -> Good(value(p,row),Lower.read(S.position(p),row)):
  match row:
    case None{}: Unit{}
    case Some{T.Row{+k,+v}}:
      %Equal.sym(Bool,Check.equal(p,One.target(k)),X.equal(S.position(p),One.position(k)),Check.equal_exact(p,One.target(k))) :
        Good(select(_,v),Lower.read(S.position(p),row))
      selected(X.equal(S.position(p),One.position(k)),S.position(p),v)

def officer_exact(+c: Lower.Cache, +p: S.Child) -> Good(officer(c,p),Lower.sparse(c,S.position(p))):
  %One.child_exact(p) : Good(officer(c,p),Lower.read(S.position(p),Lower.find(c,_)))
  known(p,Lower.find(c,One.child_key(p)))

def Hint() -> Data: Maybe<&2,Bool>

def Sure(h: Hint, won: Bool) -> Data:
  match h:
    case Some{b}: {b == won : Bool}
    case None{}: Unit

def result(on: Bool, a: Answer) -> Hint:
  match a:
    case Some{v}: Some{on && Z.loss(v)}
    case None{}: None{}

def accurate(+on: Bool, +a: Answer, +v: L.WDL, good: Good(a,v)) -> Sure(result(on,a),on && Z.loss(v)):
  match a:
    case None{}: Unit{}
    case Some{+x}: Equal.cong(L.WDL,Bool,y => on && Z.loss(y),x,v,good)

def officer_hint(c: Lower.Cache, xs: S.Rows) -> Hint:
  match xs:
    case S.Played{_,+q,True{}} <> _:
      result(W.single(E.count(q)),officer(c,q))
    case _: Some{False{}}

def officer_try(c: Lower.Cache, p: S.Position, m: Maybe<&2,C.Move>) -> Hint:
  match m:
    case None{}: Some{False{}}
    case Some{x}: officer_hint(c,Trial.play(p,x))

def officer_hinted(+c: Lower.Cache, +xs: S.Rows) -> Sure(officer_hint(c,xs),O.quick(c,xs)):
  match xs:
    case S.Played{_,+q,True{}} <> _:
      +p = S.position(q)
      %E.counted(q) : Sure(officer_hint(c,xs),W.single(_) && Z.loss(Lower.sparse(c,p)))
      accurate(W.single(E.count(q)),officer(c,q),Lower.sparse(c,p),officer_exact(c,q))
    case S.Played{_,_,False{}} <> _: {==}
    case []: {==}

def officer_tried(+c: Lower.Cache, +p: S.Position, +m: Maybe<&2,C.Move>) -> Sure(officer_try(c,p,m),O.test(c,p,m)):
  match m:
    case None{}: {==}
    case Some{+x}: officer_hinted(c,Trial.play(p,x))

def named(c: Lower.Cache, xs: Direct.Answer) -> Hint:
  match xs:
    case Some{S.Played{_,+q,True{}}}:
      result(W.single(E.count(q)),officer(c,q))
    case _: Some{False{}}

def named_exact(+c: Lower.Cache, +xs: Direct.Answer) ->
    {named(c,xs) == officer_hint(c,Direct.rows(xs)) : Hint}:
  match xs:
    case None{}: {==}
    case Some{S.Played{_,_,True{}}}: {==}
    case Some{S.Played{_,_,False{}}}: {==}

def suggest(c: Lower.Cache, q: Fixed.Target, m: Maybe<&2,C.Move>) -> Hint:
  match m:
    case None{}: Some{False{}}
    case Some{x}: named(c,Direct.play(q,x))

def suggested(+c: Lower.Cache, +q: Fixed.Target, +m: Maybe<&2,C.Move>) ->
    {suggest(c,q,m) == officer_try(c,S.sparse(q),m) : Hint}:
  match m:
    case None{}: {==}
    case Some{+x}:
      %Direct.played(q,x) : {suggest(c,q,m) == officer_hint(c,_) : Hint}
      named_exact(c,Direct.play(q,x))


def resolve(+c: Lower.Cache, +r: J.Reset) -> Answer:
  officer(c,r)

def resolved(+c: Lower.Cache, +r: J.Reset) -> Good(resolve(c,r),E.read(c,r)):
  officer_exact(c,r)
