import Base
import ../laws/laws.bend as L
import ./clock_profile.bend as P
import ./three_man_edges.bend as D
import ./three_man_index.bend as I
import ./kvk_move.bend as Move

type Entry is Data:
  Row{key: U32, profile: P.Profile}

type Table is Data:
  EmptyTable{}
  Leaf{entry: Entry}
  Branch{left: Table, right: Table}

def find_bit(t: Table, +k: U32, high: Bool) -> Maybe<&2, Entry>:
  match t high:
    case EmptyTable{} _: None{}
    case Leaf{e} _: Some{e}
    case Branch{l, _} False{}:
      +next = U32.shr(k)
      find_bit(l, next, I.bit(next, 1))
    case Branch{_, r} True{}:
      +next = U32.shr(k)
      find_bit(r, next, I.bit(next, 1))

def find(+t: Table, +k: U32) -> Maybe<&2, Entry>: find_bit(t, k, I.bit(k, 1))

def present(k: U32, e: Maybe<&2, Entry>) -> Bool:
  match e:
    case None{}: False{}
    case Some{Row{stored, _}}: U32.is_eq(k, stored)

def child(e: Maybe<&2, Entry>) -> P.Profile:
  match e:
    case None{}: P.Drawn{}
    case Some{Row{_, p}}: P.quiet(p)

def known(t: Table, e: D.Edge) -> Bool:
  match e:
    case D.Fixed{_}: True{}
    case D.Indexed{+k}: present(k, find(t, k))
    case D.Other{_, _}: False{}

def edge(t: Table, e: D.Edge) -> P.Profile:
  match e:
    case D.Fixed{v}: P.reset(v)
    case D.Indexed{k}: child(find(t, k))
    case D.Other{_, _}: P.Drawn{}

def closed(+t: Table, xs: List<&2, D.Edge>) -> Bool:
  match xs:
    case Nil{}: True{}
    case e <> rest: known(t, e) && closed(t, rest)

def best(+t: Table, xs: List<&2, D.Edge>, acc: P.Profile) -> P.Profile:
  match xs:
    case Nil{}: acc
    case e <> rest: best(t, rest, P.better(acc, edge(t, e)))

def result(t: Table, live: Bool, mate: Bool, xs: List<&2, D.Edge>) -> P.Profile:
  match live mate:
    case False{} False{}: P.Drawn{}
    case False{} True{}: P.LossIn{0n}
    case True{} _: best(t, xs, P.LossIn{0n})

def equal(a: P.Profile, b: P.Profile) -> Bool:
  match a b:
    case P.Drawn{} P.Drawn{}: True{}
    case P.WinIn{x} P.WinIn{y}: Nat.is_eq(x, y)
    case P.LossIn{x} P.LossIn{y}: Nat.is_eq(x, y)
    case _ _: False{}

def equal_sound(+a: P.Profile, +b: P.Profile, yes: {equal(a, b) == True{} : Bool}) -> {a == b : P.Profile}:
  match a b:
    case P.Drawn{} P.Drawn{}: {==}
    case P.WinIn{+x} P.WinIn{+y}: Equal.cong(Nat, P.Profile, n => P.WinIn{n}, x, y, I.clocks_agree(x, y, yes))
    case P.LossIn{+x} P.LossIn{+y}: Equal.cong(Nat, P.Profile, n => P.LossIn{n}, x, y, I.clocks_agree(x, y, yes))
    case P.WinIn{_} P.LossIn{_}: Empty.absurd({a == b : P.Profile}, Move.absurd_bool(yes))
    case P.WinIn{_} P.Drawn{}: Empty.absurd({a == b : P.Profile}, Move.absurd_bool(yes))
    case P.LossIn{_} P.WinIn{_}: Empty.absurd({a == b : P.Profile}, Move.absurd_bool(yes))
    case P.LossIn{_} P.Drawn{}: Empty.absurd({a == b : P.Profile}, Move.absurd_bool(yes))
    case P.Drawn{} P.WinIn{_}: Empty.absurd({a == b : P.Profile}, Move.absurd_bool(yes))
    case P.Drawn{} P.LossIn{_}: Empty.absurd({a == b : P.Profile}, Move.absurd_bool(yes))
