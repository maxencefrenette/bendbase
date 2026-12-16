import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./move_exact.bend as E
import ./three_man_index.bend as I
import ./three_man_graph.bend as G
import ./three_man_value.bend as V
import ./three_man_move.bend as M
import ./three_man_moves_fast.bend as Fast

# Quiet successors with canonical flags need only their table index.
# A capture of the extra man is independent of depth. Other positions keep the
# exact child so indexing cannot change a result.
type Edge is Data:
  Indexed{key: U32}
  Fixed{value: L.WDL}
  Other{child: C.Position, zero: Bool}

def quiet(+q: C.Position, +k: U32, eq: Bool) -> Edge:
  match eq:
    case True{}: Indexed{k}
    case False{}: Other{q, False{}}

# Capturing the last officer normally leaves a safe king. Only a checked
# position needs a move search to distinguish checkmate from a draw.
def terminal(checked: Bool, +p: C.Position) -> L.WDL:
  match checked:
    case False{}: L.Draw{}
    case True{}: V.terminal_value(Nat.is_lt(C.clock(p), 100n), L.no_moves(Fast.all_moves(p)))

def safe_terminal(+below: Bool, +empty: Bool) -> {L.Draw{} == V.terminal_value(below, False{} && empty) : L.WDL}:
  match below:
    case False{}: {==}
    case True{}: {==}

def terminal_exact(+check: Bool, +p: C.Position, eq: {L.in_check(p) == check : Bool}) -> {terminal(check, p) == V.terminal(p) : L.WDL}:
  match check:
    case False{}:
      %Equal.sym(Bool, L.in_check(p), False{}, eq) : {L.Draw{} == V.terminal_value(Nat.is_lt(C.clock(p), 100n), _ && L.no_moves(V.moves(p))) : L.WDL}
      safe_terminal(Nat.is_lt(C.clock(p), 100n), L.no_moves(V.moves(p)))
    case True{}:
      %Equal.sym(Bool, L.in_check(p), True{}, eq) : {terminal(True{}, p) == V.terminal_value(Nat.is_lt(C.clock(p), 100n), _ && L.no_moves(V.moves(p))) : L.WDL}
      {==}

# A bare king free of check is a draw. Retain the exact position if it
# is checked, just as for a capture with another officer still present.
def bare(check: Bool, q: C.Position) -> Edge:
  match check:
    case True{}: Other{q, True{}}
    case False{}: Fixed{L.Draw{}}

def capture(+q: C.Position, live: Bool) -> Edge:
  match live:
    case True{}: Other{q, True{}}
    case False{}: bare(Fast.in_check(G.clocked(q, 0n)), q)

def edge(r: C.MoveResult) -> Edge:
  match r:
    case C.Played{_, +q, True{}}: capture(q, M.active(G.clocked(q, 0n)))
    case C.Played{_, +q, False{}}:
      +k = I.key(q)
      quiet(q, k, I.same_position(G.clocked(q, 0n), I.position(k, 0n)))

def edges(xs: E.Rows) -> List<&2, Edge>:
  match xs:
    case Nil{}: []
    case r <> rest: edge(r) <> edges(rest)

def active_clock(+p: C.Position, +h: Nat) -> {M.active(G.clocked(p, h)) == M.active(p) : Bool}:
  match p:
    case C.Pos{_, _, _, _, _}: {==}

def at_key(+k: U32, +h: Nat) -> {G.clocked(I.position(k, 0n), h) == I.position(k, h) : C.Position}:
  match k:
    case U32{bits}: {==}

def meaning(+f: Nat, +h: Nat, e: Edge) -> L.WDL:
  match e:
    case Fixed{v}: v
    case Indexed{k}: V.at_depth(f, I.position(k, 1n+h))
    case Other{q, zero}: V.at_depth(f, G.clocked(q, C.next_clock(h, zero)))

def quiet_correct(+f: Nat, +h: Nat, +q: C.Position, +k: U32, +eq: Bool, yes: {I.same_position(G.clocked(q, 0n), I.position(k, 0n)) == eq : Bool}) ->
    {meaning(f, h, quiet(q, k, eq)) == V.at_depth(f, G.clocked(q, 1n+h)) : L.WDL}:
  match eq:
    case False{}: {==}
    case True{}:
      e = I.positions_agree(G.clocked(q, 0n), I.position(k, 0n), yes)
      %G.clock_twice(q, 0n, 1n+h) : {V.at_depth(f, I.position(k, 1n+h)) == V.at_depth(f, _) : L.WDL}
      %Equal.sym(C.Position, G.clocked(q, 0n), I.position(k, 0n), e) :
        {V.at_depth(f, I.position(k, 1n+h)) == V.at_depth(f, G.clocked(_, 1n+h)) : L.WDL}
      Equal.cong(C.Position, L.WDL, p => V.at_depth(f, p), I.position(k, 1n+h), G.clocked(I.position(k, 0n), 1n+h),
        Equal.sym(C.Position, G.clocked(I.position(k, 0n), 1n+h), I.position(k, 1n+h), at_key(k, 1n+h)))

def bare_correct(+f: Nat, +h: Nat, +q: C.Position, +check: Bool,
    no: {M.active(G.clocked(q, 0n)) == False{} : Bool}, eq: {L.in_check(G.clocked(q, 0n)) == check : Bool}) ->
    {meaning(f, h, bare(check, q)) == V.at_depth(f, G.clocked(q, 0n)) : L.WDL}:
  match check:
    case True{}: {==}
    case False{}:
      +p = G.clocked(q, 0n)
      Equal.trans(L.WDL, L.Draw{}, V.terminal(p), V.at_depth(f, p),
        terminal_exact(False{}, p, eq),
        Equal.sym(L.WDL, V.at_depth(f, p), V.terminal(p), V.inactive(f, p, V.no_extra(p, no))))

def capture_correct(+f: Nat, +h: Nat, +q: C.Position, +on: Bool, e: {M.active(G.clocked(q, 0n)) == on : Bool}) ->
    {meaning(f, h, capture(q, on)) == V.at_depth(f, G.clocked(q, 0n)) : L.WDL}:
  match on:
    case True{}: {==}
    case False{}:
      +p = G.clocked(q, 0n)
      bare_correct(f, h, q, Fast.in_check(p), e, Equal.sym(Bool, Fast.in_check(p), L.in_check(p), Fast.check_exact(p)))

def edge_correct(+f: Nat, +h: Nat, +r: C.MoveResult) ->
    {meaning(f, h, edge(r)) == V.at_depth(f, L.child(G.advance(h, r))) : L.WDL}:
  match r:
    case C.Played{_, +q, True{}}: capture_correct(f, h, q, M.active(G.clocked(q, 0n)), {==})
    case C.Played{_, +q, False{}}:
      +k = I.key(q)
      quiet_correct(f, h, q, k, I.same_position(G.clocked(q, 0n), I.position(k, 0n)), {==})
