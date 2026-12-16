import Base
import ./pending_edges.bend as J
import ./pawn_sparse.bend as Sparse
import ./fixed_trial.bend as Direct
import ./fixed_board.bend as Fixed
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./three_man_sparse.bend as One
import ./sparse_moves.bend as S
import ./pawn_cache.bend as B
import ./pawn_sparse_cache.bend as R
import ./four_man_sparse_edges.bend as E
import ./single_move.bend as Trial
import ./pawn_win.bend as P

import ./wave_reply.bend as H

def kings(p: S.Position) -> R.Answer:
  match p:
    case S.Pos{b,w,r,e,_}: H.select(Bool.not(S.checked(S.Pos{b,w,r,e,0n})),L.Draw{})

def minimal(n: Nat, p: S.Position) -> R.Answer:
  match n:
    case 0n: kings(p)
    case 1n+_: None{}

def fill(a: R.Answer, +p: S.Position) -> R.Answer:
  match a:
    case Some{v}: Some{v}
    case None{}: minimal(E.weight(p),p)

def pawn(+c: B.Stock, +p: S.Position) -> R.Answer:
  fill(R.probe(c,p),p)

def terminal(+check: Bool, +p: S.Position) -> H.Good(H.select(Bool.not(check),L.Draw{}),One.terminal(check,p)):
  match check:
    case False{}: {==}
    case True{}: Unit{}

def bare(+p: S.Position) -> H.Good(kings(p),R.bare(p)):
  match p:
    case S.Pos{+b,+w,+r,+e,_}:
      +q = {S.Pos{b,w,r,e,0n} : S.Position}
      terminal(S.checked(q),q)

def fallback(+n: Nat, +c: B.Stock, +p: S.Position) -> H.Good(minimal(n,p),R.miss(n,c,p)):
  match n:
    case 0n: bare(p)
    case 1n+_: Unit{}

def filled(+a: R.Answer, +c: B.Stock, +p: S.Position) -> H.Good(fill(a,p),R.finish(a,c,p)):
  match a:
    case Some{_}: {==}
    case None{}: fallback(E.weight(p),c,p)

def pawn_exact(+c: B.Stock, +p: S.Position) -> H.Good(pawn(c,p),R.reset(c,p)):
  filled(R.probe(c,p),c,p)

def prefer(a: R.Answer, c: B.Stock, q: S.Child) -> R.Answer:
  match a:
    case Some{v}: Some{v}
    case None{}: pawn(c,S.position(q))

def preferred(+a: R.Answer, +c: B.Stock, +q: S.Child) -> H.Good(prefer(a,c,q),R.chosen(a,c,q)):
  match a:
    case Some{_}: {==}
    case None{}: pawn_exact(c,S.position(q))

def pawn_hint(+c: B.Stock, xs: S.Rows) -> H.Hint:
  match xs:
    case S.Played{_,+q,True{}} <> _:
      H.result(True{},prefer(R.guess(c,q),c,q))
    case _: Some{False{}}

def pawn_try(c: B.Stock, p: S.Position, m: Maybe<&2,C.Move>) -> H.Hint:
  match m:
    case None{}: Some{False{}}
    case Some{x}: pawn_hint(c,Trial.play(p,x))

def pawn_hinted(+c: B.Stock, +xs: S.Rows) -> H.Sure(pawn_hint(c,xs),P.quick(c,xs)):
  match xs:
    case S.Played{_,+q,True{}} <> _:
      +a = R.guess(c,q)
      H.accurate(True{},prefer(a,c,q),R.chosen(a,c,q),preferred(a,c,q))
    case S.Played{_,_,False{}} <> _: {==}
    case []: {==}

def pawn_tried(+c: B.Stock, +p: S.Position, +m: Maybe<&2,C.Move>) -> H.Sure(pawn_try(c,p,m),P.test(c,p,m)):
  match m:
    case None{}: {==}
    case Some{+x}: pawn_hinted(c,Trial.play(p,x))

def named(+c: B.Stock, xs: Direct.Answer) -> H.Hint:
  match xs:
    case Some{S.Played{_,+q,True{}}}:
      H.result(True{},prefer(R.guess(c,q),c,q))
    case _: Some{False{}}

def named_exact(+c: B.Stock, +xs: Direct.Answer) ->
    {named(c,xs) == pawn_hint(c,Direct.rows(xs)) : H.Hint}:
  match xs:
    case None{}: {==}
    case Some{S.Played{_,_,True{}}}: {==}
    case Some{S.Played{_,_,False{}}}: {==}

def suggest(c: B.Stock, q: Fixed.Target, m: Maybe<&2,C.Move>) -> H.Hint:
  match m:
    case None{}: Some{False{}}
    case Some{x}: named(c,Direct.play(q,x))

def suggested(+c: B.Stock, +q: Fixed.Target, +m: Maybe<&2,C.Move>) ->
    {suggest(c,q,m) == pawn_try(c,S.sparse(q),m) : H.Hint}:
  match m:
    case None{}: {==}
    case Some{+x}:
      %Direct.played(q,x) : {suggest(c,q,m) == pawn_hint(c,_) : H.Hint}
      named_exact(c,Direct.play(q,x))


def resolve(+c: B.Stock, +q: J.Reset) -> R.Answer:
  prefer(R.guess(c,q),c,q)

def resolved(+c: B.Stock, +q: J.Reset) -> H.Good(resolve(c,q),Sparse.read(c,q)):
  preferred(R.guess(c,q),c,q)
