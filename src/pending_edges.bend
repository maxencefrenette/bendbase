import Base
import ./previous_mover.bend as PreviousMover
import ./three_man_index.bend as Three
import ./three_man_graph.bend as G
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./table_address.bend as A
import ./sparse_moves.bend as S
import ./four_man_graph.bend as D

# The move loop emits packed addresses immediately. Only zeroing moves
# and exceptional positions need to retain a board until lookup.
def Pending() -> Data: D.Links<S.Position, S.Position>

def quiet(q: S.Child, k: A.Key, on: Bool, same: Bool, rest: Pending) -> Pending:
  match on same:
    case True{} True{}: D.link(~S.Position, ~S.Position, k, rest)
    case _ _: D.Other{S.position(q), False{}, rest}

def finish(~X: Data, ~read: @+c:X -> @+p:S.Position -> L.WDL, +cache: X, xs: Pending) -> D.Edges:
  match xs:
    case D.End{}: D.End{}
    case D.Indexed{a, t}: D.Indexed{a, finish(~X, ~read, cache, t)}
    case D.TwoKeys{a, b, t}: D.TwoKeys{a, b, finish(~X, ~read, cache, t)}
    case D.ThreeKeys{a, b, c, t}: D.ThreeKeys{a, b, c, finish(~X, ~read, cache, t)}
    case D.FourKeys{a, b, c, d, t}: D.FourKeys{a, b, c, d, finish(~X, ~read, cache, t)}
    case D.Wide{k, t}: D.Wide{k, finish(~X, ~read, cache, t)}
    case D.Other{p, z, t}: D.Other{S.expand(p), z, finish(~X, ~read, cache, t)}
    case D.Fixed{p, t}: D.Fixed{read(cache, p), finish(~X, ~read, cache, t)}

def packed(~X: Data, ~read: @+c:X -> @+p:S.Position -> L.WDL, +cache: X, +small: Bool, +lo: U32, +hi: U32, +top: U32, +xs: Pending) ->
    {finish(~X, ~read, cache, D.pack(~S.Position, ~S.Position, small, lo, hi, top, xs)) ==
     D.pack(~L.WDL, ~C.Position, small, lo, hi, top, finish(~X, ~read, cache, xs)) : D.Edges}:
  match small xs:
    case False{} _: {==}
    case True{} D.End{}: {==}
    case True{} D.Indexed{_, _}: {==}
    case True{} D.TwoKeys{_, _, _}: {==}
    case True{} D.ThreeKeys{_, _, _, _}: {==}
    case True{} D.FourKeys{_, _, _, _, _}: {==}
    case True{} D.Wide{_, _}: {==}
    case True{} D.Other{_, _, _}: {==}
    case True{} D.Fixed{_, _}: {==}

def linked(~X: Data, ~read: @+c:X -> @+p:S.Position -> L.WDL, +cache: X, +k: A.Key, +xs: Pending) ->
    {finish(~X, ~read, cache, D.link(~S.Position, ~S.Position, k, xs)) == D.prepend(k, finish(~X, ~read, cache, xs)) : D.Edges}:
  match k:
    case A.Words{+lo, +hi, +top}: packed(~X, ~read, cache, U32.is_eq(hi, 0) && U32.is_eq(top, 0), lo, hi, top, xs)

def quiet_exact(~X: Data, ~read: @+c:X -> @+p:S.Position -> L.WDL, +cache: X, +q: S.Child, +k: A.Key, +on: Bool, +same: Bool, +rest: Pending) ->
    {finish(~X, ~read, cache, quiet(q, k, on, same, rest)) == D.quiet(S.expand(S.position(q)), k, on, same, finish(~X, ~read, cache, rest)) : D.Edges}:
  match on same:
    case True{} True{}: linked(~X, ~read, cache, k, rest)
    case True{} False{}: {==}
    case False{} _: {==}

def empty(xs: Pending) -> Bool:
  match xs:
    case D.End{}: True{}
    case _: False{}

def stored(+small: Bool, +lo: U32, +hi: U32, +top: U32, +xs: Pending) ->
    {empty(D.pack(~S.Position, ~S.Position, small, lo, hi, top, xs)) == False{} : Bool}:
  match small xs:
    case False{} _: {==}
    case True{} D.End{}: {==}
    case True{} D.Indexed{_, _}: {==}
    case True{} D.TwoKeys{_, _, _}: {==}
    case True{} D.ThreeKeys{_, _, _, _}: {==}
    case True{} D.FourKeys{_, _, _, _, _}: {==}
    case True{} D.Wide{_, _}: {==}
    case True{} D.Other{_, _, _}: {==}
    case True{} D.Fixed{_, _}: {==}

def present(+k: A.Key, +rest: Pending) ->
    {empty(D.link(~S.Position, ~S.Position, k, rest)) == False{} : Bool}:
  match k:
    case A.Words{+lo, +hi, +top}: stored(U32.is_eq(hi, 0) && U32.is_eq(top, 0), lo, hi, top, rest)

def played(+q: S.Child, +k: A.Key, +on: Bool, +same: Bool, +rest: Pending) ->
    {empty(quiet(q, k, on, same, rest)) == False{} : Bool}:
  match on same:
    case True{} True{}: present(k, rest)
    case True{} False{}: {==}
    case False{} _: {==}

def and_true(+x: Bool) -> {x == x && True{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def retained(+on: Bool, +inside: Bool, +p: C.Position, ok: {PreviousMover.safe(p) == True{} : Bool}) ->
    {D.gate(on, u => inside) == D.gate(on, u => inside && PreviousMover.safe(p)) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool, PreviousMover.safe(p), True{}, ok) : {inside == inside && _ : Bool}
      and_true(inside)

def missed(+q: C.Position, +k: A.Key, +on: Bool, +t: D.Edges) ->
    {D.quiet(q, k, on, False{}, t) == D.Other{q, False{}, t} : D.Edges}:
  match on:
    case False{}: {==}
    case True{}: {==}

# A legal destination already passed king safety in the move loop. Only
# a successful round trip can select a slot, so no second scan is needed.
def permitted(+q: S.Child, +k: A.Key, +p: C.Position, +on: Bool, +inside: Bool, +same: Bool, +t: D.Edges,
    ok: {PreviousMover.child(q) == True{} : Bool}, eq: {Three.same_position(G.clocked(S.expand(S.position(q)), 0n), p) == same : Bool}) ->
    {D.quiet(S.expand(S.position(q)), k, D.gate(on, u => inside), same, t) ==
     D.quiet(S.expand(S.position(q)), k, D.gate(on, u => inside && PreviousMover.safe(p)), same, t) : D.Edges}:
  match same:
    case True{}:
      +v = S.expand(S.position(q))
      %retained(on, inside, p, PreviousMover.roundtrip(q, p, ok, eq)) :
        {D.quiet(v, k, D.gate(on, u => inside), True{}, t) == D.quiet(v, k, _, True{}, t) : D.Edges}
      {==}
    case False{}:
      +v = S.expand(S.position(q))
      +x = D.gate(on, u => inside)
      +y = D.gate(on, u => inside && PreviousMover.safe(p))
      Equal.trans(D.Edges, D.quiet(v, k, x, False{}, t), D.Other{v, False{}, t}, D.quiet(v, k, y, False{}, t),
        missed(v, k, x, t), Equal.sym(D.Edges, D.quiet(v, k, y, False{}, t), D.Other{v, False{}, t}, missed(v, k, y, t)))
