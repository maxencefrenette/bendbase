import Base
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./symmetric_fold.bend as Fold
import ./symmetric_moves.bend as M
import ./symmetric_attacks.bend as A
import ./mapped_board.bend as B
import ./board_symmetry.bend as S
import ./three_man_material.bend as Q
import ./mapped_material.bend as Material
import ./pawn_value.bend as PV
import ./material_weight.bend as W
import ./three_man_value.bend as V
import ./four_man_value.bend as F
import ./kvk_move.bend as Move

def verdict(+limit: Bool, +a: Bool, +b: Bool, +x: Bool, +y: Bool, safe: {a == b : Bool}, no_moves: {x == y : Bool}) ->
    {V.terminal_value(limit,Bool.not(a) && x) == V.terminal_value(limit,Bool.not(b) && y) : L.WDL}:
  %safe : {V.terminal_value(limit,Bool.not(a) && x) == V.terminal_value(limit,Bool.not(_) && y) : L.WDL}
  %no_moves : {V.terminal_value(limit,Bool.not(a) && x) == V.terminal_value(limit,Bool.not(a) && _) : L.WDL}
  {==}

def terminal(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +w: Bool, +h: Nat, +ep: U32, +ok: S.Good(f, g), +boards: B.Match(f, r, a, b)) ->
    {V.terminal(M.position(a, w, h, ep)) == V.terminal(M.position(b, B.color(r, w), h, S.ep(f, ep))) : L.WDL}:
  +p = M.position(a, w, h, ep)
  +v = B.color(r, w)
  +q = M.position(b, v, h, S.ep(f, ep))
  +limit = Nat.is_lt(h, 100n)
  verdict(limit,C.king_safe(64n,a,w),C.king_safe(64n,b,v),L.no_moves(V.moves(p)),L.no_moves(V.moves(q)),
    A.safe(f,g,r,a,b,w,ok,boards),Fold.empty(f,g,r,a,b,w,h,ep,ok,boards))

def active(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +w: Bool, +h: Nat, +ep: U32, +ok: S.Good(f, g), +boards: B.Match(f, r, a, b)) ->
    {V.live(M.position(a, w, h, ep)) == V.live(M.position(b, B.color(r, w), h, S.ep(f, ep))) : Bool}:
  +p = M.position(a, w, h, ep)
  +q = M.position(b, B.color(r, w), h, S.ep(f, ep))
  %Material.extra(f, g, r, a, b, ok, boards) : {V.live(p) == _ && Bool.not(L.no_moves(V.moves(q))) : Bool}
  %Fold.empty(f, g, r, a, b, w, h, ep, ok, boards) : {V.live(p) == Q.has_extra(a) && Bool.not(_) : Bool}
  {==}

def play(+p: C.Position, +q: C.Position, +l: Bool, +m: Bool, +x: L.WDL, +y: L.WDL,
         live: {l == m : Bool}, end: {V.terminal(p) == V.terminal(q) : L.WDL}, next: {x == y : L.WDL}) ->
    {V.select(l, p, u => x) == V.select(m, q, u => y) : L.WDL}:
  match l m:
    case False{} False{}: end
    case True{} True{}: next
    case True{} False{}: Empty.absurd({x == V.terminal(q) : L.WDL}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, live)))
    case False{} True{}: Empty.absurd({V.terminal(p) == y : L.WDL}, Move.absurd_bool(live))

def three(+n: Nat, +f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +w: Bool, +h: Nat, +ep: U32, +ok: S.Good(f, g), +boards: B.Match(f, r, a, b)) ->
    {V.at_depth(n, M.position(a, w, h, ep)) == V.at_depth(n, M.position(b, B.color(r, w), h, S.ep(f, ep))) : L.WDL}:
  match n:
    case 0n: terminal(f, g, r, a, b, w, h, ep, ok, boards)
    case 1n++j:
      +p = M.position(a, w, h, ep)
      +q = M.position(b, B.color(r, w), h, S.ep(f, ep))
      play(p, q, V.live(p), V.live(q), V.fold(j, V.moves(p), L.Loss{}), V.fold(j, V.moves(q), L.Loss{}),
        active(f, g, r, a, b, w, h, ep, ok, boards), terminal(f, g, r, a, b, w, h, ep, ok, boards),
        Fold.best(f, g, r, a, b, w, h, ep, Fold.Three{}, j, ok, boards, +x => +y => +v => +t => +e => pair => three(j, f, g, r, x, y, v, t, e, ok, pair)))

def select(+p: C.Position, +q: C.Position, +l: Bool, +m: Bool, +x: L.WDL, +y: L.WDL,
           same: {l == m : Bool}, small: {V.value(p) == V.value(q) : L.WDL}, large: {x == y : L.WDL}) ->
    {F.select(l, p, u => x) == F.select(m, q, u => y) : L.WDL}:
  match l m:
    case True{} True{}: small
    case False{} False{}: large
    case True{} False{}: Empty.absurd({V.value(p) == y : L.WDL}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, same)))
    case False{} True{}: Empty.absurd({x == V.value(q) : L.WDL}, Move.absurd_bool(same))

def small(+f: U32, +r: Bool, +a: C.Board, +b: C.Board, boards: B.Match(f, r, a, b)) ->
    {W.single(W.board(a)) == W.single(W.board(b)) : Bool}:
  Equal.cong(Nat, Bool, W.single, W.board(a), W.board(b), B.weight(f, r, a, b, boards))

def four(+n: Nat, +f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +w: Bool, +h: Nat, +ep: U32, +ok: S.Good(f, g), +boards: B.Match(f, r, a, b)) ->
    {F.layer(n, M.position(a, w, h, ep)) == F.layer(n, M.position(b, B.color(r, w), h, S.ep(f, ep))) : L.WDL}:
  match n:
    case 0n:
      +p = M.position(a, w, h, ep)
      +q = M.position(b, B.color(r, w), h, S.ep(f, ep))
      select(p, q, W.single(W.board(a)), W.single(W.board(b)), V.terminal(p), V.terminal(q), small(f, r, a, b, boards),
        three(Nat.sub(100n, h), f, g, r, a, b, w, h, ep, ok, boards), terminal(f, g, r, a, b, w, h, ep, ok, boards))
    case 1n++j:
      +p = M.position(a, w, h, ep)
      +q = M.position(b, B.color(r, w), h, S.ep(f, ep))
      +x = F.fold(j, V.moves(p), L.Loss{})
      +y = F.fold(j, V.moves(q), L.Loss{})
      +live = Equal.cong(Bool, Bool, Bool.not, L.no_moves(V.moves(p)), L.no_moves(V.moves(q)), Fold.empty(f, g, r, a, b, w, h, ep, ok, boards))
      select(p, q, W.single(W.board(a)), W.single(W.board(b)), F.play(p, u => x), F.play(q, u => y), small(f, r, a, b, boards),
        three(Nat.sub(100n, h), f, g, r, a, b, w, h, ep, ok, boards),
        play(p, q, Bool.not(L.no_moves(V.moves(p))), Bool.not(L.no_moves(V.moves(q))), x, y, live,
          terminal(f, g, r, a, b, w, h, ep, ok, boards),
          Fold.best(f, g, r, a, b, w, h, ep, Fold.Four{}, j, ok, boards, +i => +k => +v => +t => +e => pair => four(j, f, g, r, i, k, v, t, e, ok, pair))))

# A pawn move resets the clock. Compare the search at one common depth
# that is sufficient for both positions, since their budgets may differ.
def decide(+old: Bool, +below: Bool, +p: C.Position, +q: C.Position, +l: L.WDL, +u: L.WDL,
           small: {F.value(p) == F.value(q) : L.WDL}, same: {F.play(p, t => l) == F.play(q, t => u) : L.WDL}) ->
    {PV.decide(old, below, p, t => l) == PV.decide(old, below, q, t => u) : L.WDL}:
  match old below:
    case True{} _: small
    case False{} False{}: {==}
    case False{} True{}: same

def step(+n: Nat, +f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +w: Bool, +h: Nat, +ep: U32,
         +ok: S.Good(f, g), +boards: B.Match(f, r, a, b),
         next: {PV.run(n, V.moves(M.position(a, w, h, ep)), L.Loss{}, PV.Fold{}) ==
           PV.run(n, V.moves(M.position(b, B.color(r, w), h, S.ep(f, ep))), L.Loss{}, PV.Fold{}) : L.WDL}) ->
    {Fold.score(Fold.Pawns{}, 1n+n, M.position(a, w, h, ep)) == Fold.score(Fold.Pawns{}, 1n+n, M.position(b, B.color(r, w), h, S.ep(f, ep))) : L.WDL}:
  +p = M.position(a, w, h, ep)
  +q = M.position(b, B.color(r, w), h, S.ep(f, ep))
  +limit = Nat.is_lt(h, 100n)
  +x = PV.run(n, V.moves(p), L.Loss{}, PV.Fold{})
  +y = PV.run(n, V.moves(q), L.Loss{}, PV.Fold{})
  +live = Equal.cong(Bool, Bool, Bool.not, L.no_moves(V.moves(p)), L.no_moves(V.moves(q)), Fold.empty(f, g, r, a, b, w, h, ep, ok, boards))
  %B.weight(f, r, a, b, boards) :
    {PV.decide(PV.legacy(W.board(a)), limit, p, t => x) == PV.decide(PV.legacy(_), limit, q, t => y) : L.WDL}
  decide(PV.legacy(W.board(a)), limit, p, q, x, y, four(Nat.sub(100n, h), f, g, r, a, b, w, h, ep, ok, boards),
    play(p, q, Bool.not(L.no_moves(V.moves(p))), Bool.not(L.no_moves(V.moves(q))), x, y, live,
      terminal(f, g, r, a, b, w, h, ep, ok, boards), next))

def search(+n: Nat, +f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +w: Bool, +h: Nat, +ep: U32, +ok: S.Good(f, g), +boards: B.Match(f, r, a, b)) ->
    {Fold.score(Fold.Pawns{}, n, M.position(a, w, h, ep)) == Fold.score(Fold.Pawns{}, n, M.position(b, B.color(r, w), h, S.ep(f, ep))) : L.WDL}:
  match n:
    case 0n: terminal(f, g, r, a, b, w, h, ep, ok, boards)
    case 1n: step(0n, f, g, r, a, b, w, h, ep, ok, boards, {==})
    case 2n++j:
      step(1n+j, f, g, r, a, b, w, h, ep, ok, boards,
        Fold.best(f, g, r, a, b, w, h, ep, Fold.Pawns{}, j, ok, boards, +x => +y => +v => +t => +e => pair => search(j, f, g, r, x, y, v, t, e, ok, pair)))

def pawns(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +w: Bool, +h: Nat, +ep: U32, +ok: S.Good(f, g), +boards: B.Match(f, r, a, b)) ->
    {PV.value(M.position(a, w, h, ep)) == PV.value(M.position(b, B.color(r, w), h, S.ep(f, ep))) : L.WDL}:
  +p = M.position(a, w, h, ep)
  +q = M.position(b, B.color(r, w), h, S.ep(f, ep))
  +x = PV.budget(p)
  +y = PV.budget(q)
  +n = Nat.add(x, y)
  left = W.upper(x, Nat.add(y, x), n, W.commute(y, x), W.allowance(y, x))
  %PV.enough(n, p, left) : {_ == PV.value(q) : L.WDL}
  %PV.enough(n, q, W.allowance(x, y)) : {Fold.score(Fold.Pawns{}, n, p) == _ : L.WDL}
  search(n, f, g, r, a, b, w, h, ep, ok, boards)
