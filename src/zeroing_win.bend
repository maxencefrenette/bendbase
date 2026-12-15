import Base
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./move_exact.bend as E
import ./kvk_move.bend as Move
import ./three_man_graph.bend as G
import ./four_man_graph.bend as D

# A legal capture or pawn move resets the clock, independently of the
# clock at its parent. A single losing child therefore wins every layer.
def loss(v: L.WDL) -> Bool:
  match v:
    case L.Loss{}: True{}
    case _: False{}

def lost(+v: L.WDL, yes: {loss(v) == True{} : Bool}) -> {v == L.Loss{} : L.WDL}:
  match v:
    case L.Loss{}: {==}
    case L.Win{}: Empty.absurd({v == L.Loss{} : L.WDL}, Move.absurd_bool(yes))
    case L.Draw{}: Empty.absurd({v == L.Loss{} : L.WDL}, Move.absurd_bool(yes))

def enough(+v: L.WDL) -> {L.Win{} == L.better(v, L.Win{}) : L.WDL}:
  match v:
    case L.Win{}: {==}
    case L.Draw{}: {==}
    case L.Loss{}: {==}

def Hit(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, xs: E.Rows) -> Data:
  match xs:
    case C.Played{_, p, True{}} <> _: {value(f, G.clocked(p, 0n)) == L.Loss{} : L.WDL}
    case _: Empty

def fold(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, xs: E.Rows, v: L.WDL) -> L.WDL:
  match xs:
    case Nil{}: v
    case r <> t: fold(~value, f, t, L.better(v, L.flip(value(f, L.child(r)))))

def won(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +xs: E.Rows) -> {fold(~value, f, xs, L.Win{}) == L.Win{} : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +r <> +t:
      %D.won(L.flip(value(f, L.child(r)))) : {fold(~value, f, t, _) == L.Win{} : L.WDL}
      won(~value, f, t)

def head(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +r: C.MoveResult, +xs: E.Rows, +filtered: E.Rows, +h: Nat, +v: L.WDL,
         yes: Hit(~value, f, r <> filtered)) ->
    {fold(~value, f, G.rows(h, r <> xs), v) == L.Win{} : L.WDL}:
  match r:
    case C.Played{_, _, False{}}: Empty.absurd({fold(~value, f, G.rows(h, r <> xs), v) == L.Win{} : L.WDL}, yes)
    case C.Played{_, +p, True{}}:
      +tail = G.rows(h, xs)
      %Equal.sym(L.WDL, value(f, G.clocked(p, 0n)), L.Loss{}, yes) :
        {fold(~value, f, tail, L.better(v, L.flip(_))) == L.Win{} : L.WDL}
      %enough(v) : {fold(~value, f, tail, _) == L.Win{} : L.WDL}
      won(~value, f, tail)

def step(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +matched: Bool, +r: C.MoveResult, +xs: E.Rows, +filtered: E.Rows, +h: Nat, +v: L.WDL,
         rest: Hit(~value, f, filtered) -> {fold(~value, f, G.rows(h, xs), L.better(v, L.flip(value(f, L.child(G.advance(h, r)))))) == L.Win{} : L.WDL},
         yes: Hit(~value, f, List.filter.put(C.MoveResult, r, filtered, matched))) ->
    {fold(~value, f, G.rows(h, r <> xs), v) == L.Win{} : L.WDL}:
  match matched:
    case False{}: rest(yes)
    case True{}: head(~value, f, r, xs, filtered, h, v, yes)

def optimal(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +m: C.Move, +xs: E.Rows, +h: Nat, +v: L.WDL,
            yes: Hit(~value, f, L.for_move(m, xs))) ->
    {fold(~value, f, G.rows(h, xs), v) == L.Win{} : L.WDL}:
  match xs:
    case Nil{}: Empty.absurd({fold(~value, f, G.rows(h, xs), v) == L.Win{} : L.WDL}, yes)
    case +r <> +t:
      +next = L.better(v, L.flip(value(f, L.child(G.advance(h, r)))))
      step(~value, f, C.same(m, L.move_of(r)), r, t, L.for_move(m, t), h, v, ok => optimal(~value, f, m, t, h, next, ok), yes)

def Goal(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +xs: E.Rows, +h: Nat) -> Data:
  Sigma<&2, &2, {L.no_moves(xs) == False{} : Bool}, _ => {fold(~value, f, G.rows(h, xs), L.Loss{}) == L.Win{} : L.WDL}>

def witness(~value: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +m: C.Move, +xs: E.Rows, +h: Nat,
            yes: Hit(~value, f, L.for_move(m, xs))) -> Goal(~value, f, xs, h):
  match xs:
    case Nil{}: Empty.absurd(Goal(~value, f, xs, h), yes)
    case _ <> _: ({==}, optimal(~value, f, m, xs, h, L.Loss{}, yes))
