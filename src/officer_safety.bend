import Base
import ./square_index.bend as Index
import ../laws/move_rules.bend as C
import ./material_weight.bend as W
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./square_range.bend as Range

# If lifting a knight, bishop, rook or queen leaves the king safe, we
# can use the same safety result on every landing. Placing a friendly
# officer can obstruct a line or replace an attacker, never create one.
def Implies(-a: Bool, -b: Bool) -> Type: {a == True{} : Bool} -> {b == True{} : Bool}

def both(+a: Bool, +b: Bool, +x: Bool, +y: Bool, f: Implies(a, x), g: Implies(b, y)) -> Implies(a && b, x && y):
  +ok => Range.holds(x, y, f(K.and_left(a, b, ok)), g(K.and_right(a, b, ok)))

def true_right(+x: Bool) -> {x || True{} == True{} : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def either(+a: Bool, +b: Bool, +x: Bool, +y: Bool, f: Implies(a, x), g: Implies(b, y)) -> Implies(a || b, x || y):
  match a:
    case True{}:
      ok =>
        %Equal.sym(Bool, x, True{}, f({==})) : {_ || y == True{} : Bool}
        {==}
    case False{}:
      ok =>
        %Equal.sym(Bool, y, True{}, g(ok)) : {x || _ == True{} : Bool}
        true_right(x)

def negative(+a: Bool, +b: Bool, f: Implies(a, b)) -> Implies(Bool.not(b), Bool.not(a)):
  match a:
    case False{}: _ => {==}
    case True{}:
      ok => Empty.absurd({Bool.not(a) == True{} : Bool}, Move.absurd_bool(Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, K.not_true(b, ok)), f({==}))))

def add(+a: Bool, +b: Bool) -> Implies(b, a || b):
  match a:
    case True{}: _ => {==}
    case False{}: x => x

def clear(+board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +s: U32, +a: U32, +b: U32) ->
    Implies(C.clear(W.set(board, i, C.Man{w, k}), s, a, b), C.clear(board, s, a, b)):
  match board i:
    case Nil{} _: x => x
    case +h <> +t 0n:
      +skip = U32.is_ge(s, 64)
      +off = Bool.not(C.between(a, b, s))
      +v = C.vacant(h)
      +rest = C.clear(t, U32.inc(s), a, b)
      either(skip, off && rest, skip, (v || off) && rest, x => x, both(off, rest, v || off, rest, add(v, off), x => x))
    case +h <> +t 1n++j:
      +skip = U32.is_ge(s, 64)
      +free = C.vacant(h) || Bool.not(C.between(a, b, s))
      +p = U32.inc(s)
      +x = C.clear(W.set(t, j, C.Man{w, k}), p, a, b)
      +y = C.clear(t, p, a, b)
      either(skip, free && x, skip, free && y, v => v, both(free, x, free, y, v => v, clear(t, j, w, k, p, a, b)))

def ray(+shape: Bool, +board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32) ->
    Implies(shape && C.clear(W.set(board, i, C.Man{w, k}), 0, a, b), shape && C.clear(board, 0, a, b)):
  +x = C.clear(W.set(board, i, C.Man{w, k}), 0, a, b)
  both(shape, x, shape, C.clear(board, 0, a, b), v => v, clear(board, i, w, k, 0, a, b))

def move(+board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +c: Bool, +p: C.KindOfMan) ->
    Implies(C.attacks_from(W.set(board, i, C.Man{w, k}), c, p, a, b), C.attacks_from(board, c, p, a, b)):
  match p:
    case C.Knight{}: x => x
    case C.King{}: x => x
    case C.Pawn{}: x => x
    case C.Bishop{}:
      +diag = U32.is_eq(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b)))
      ray(U32.is_ne(a, b) && diag, board, i, w, k, a, b)
    case C.Rook{}:
      +straight = U32.is_eq(C.file(a), C.file(b)) || U32.is_eq(C.rank(a), C.rank(b))
      ray(U32.is_ne(a, b) && straight, board, i, w, k, a, b)
    case C.Queen{}:
      +x = C.delta(C.file(a), C.file(b))
      +y = C.delta(C.rank(a), C.rank(b))
      ray(U32.is_ne(a, b) && (U32.is_eq(x, 0) || U32.is_eq(y, 0) || U32.is_eq(x, y)), board, i, w, k, a, b)

def Changes(-x: C.Cell, -y: C.Cell, -new: C.Cell) -> Data:
  Either<&2, &2, {y == x : C.Cell}, {y == new : C.Cell}>

def edit(+board: C.Board, +i: Nat, +j: Nat, +new: C.Cell) ->
    Changes(W.cell(board, j), W.cell(W.set(board, i, new), j), new):
  match board i j:
    case Nil{} _ _: Inl{{==}}
    case _ <> _ 0n 0n: Inr{{==}}
    case _ <> _ 0n 1n+_: Inl{{==}}
    case _ <> _ 1n+_ 0n: Inl{{==}}
    case _ <> +t 1n++p 1n++q: edit(t, p, q, new)

def same(+board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +x: C.Cell) ->
    Implies(C.attacker(W.set(board, i, C.Man{w, k}), Bool.not(w), a, b, x), C.attacker(board, Bool.not(w), a, b, x)):
  match x:
    case C.Vacant{}: v => v
    case C.Man{+c, +p}:
      +enemy = Bool.not(Bool.xor(c, Bool.not(w)))
      +t = W.set(board, i, C.Man{w, k})
      both(enemy, C.attacks_from(t, c, p, a, b), enemy, C.attacks_from(board, c, p, a, b), v => v,
        move(board, i, w, k, a, b, c, p))

def friendly(+t: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +v: Bool) ->
    Implies(C.attacker(t, Bool.not(w), a, b, C.Man{w, k}), v):
  match w:
    case False{}: bad => Empty.absurd({v == True{} : Bool}, Move.absurd_bool(bad))
    case True{}: bad => Empty.absurd({v == True{} : Bool}, Move.absurd_bool(bad))

def attacker(+board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +x: C.Cell, +y: C.Cell, at: Changes(x, y, C.Man{w, k})) ->
    Implies(C.attacker(W.set(board, i, C.Man{w, k}), Bool.not(w), a, b, y), C.attacker(board, Bool.not(w), a, b, x)):
  match at:
    case Inl{eq}:
      %Equal.sym(C.Cell, y, x, eq) :
        Implies(C.attacker(W.set(board, i, C.Man{w, k}), Bool.not(w), a, b, _), C.attacker(board, Bool.not(w), a, b, x))
      same(board, i, w, k, a, b, x)
    case Inr{eq}:
      %Equal.sym(C.Cell, y, C.Man{w, k}, eq) :
        Implies(C.attacker(W.set(board, i, C.Man{w, k}), Bool.not(w), a, b, _), C.attacker(board, Bool.not(w), a, b, x))
      friendly(W.set(board, i, C.Man{w, k}), w, k, a, b, C.attacker(board, Bool.not(w), a, b, x))

def threatens(+board: C.Board, +w: Bool, +a: U32, +b: U32) -> Bool:
  C.attacker(board, Bool.not(w), a, b, C.at(board, a))

def step(+n: Nat, +board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +s: U32,
         rest: Implies(C.attacked(W.set(board, i, C.Man{w, k}), n, Bool.not(w), s), C.attacked(board, n, Bool.not(w), s))) ->
    Implies(threatens(W.set(board, i, C.Man{w, k}), w, U32.from_nat(n), s) || C.attacked(W.set(board, i, C.Man{w, k}), n, Bool.not(w), s),
            threatens(board, w, U32.from_nat(n), s) || C.attacked(board, n, Bool.not(w), s)):
  +t = W.set(board, i, C.Man{w, k})
  +a = U32.from_nat(n)
  +c = Bool.not(w)
  either(threatens(t, w, a, s), C.attacked(t, n, c, s), threatens(board, w, a, s), C.attacked(board, n, c, s),
    attacker(board, i, w, k, a, s, C.at(board, a), C.at(t, a), edit(board, i, U32.to_nat(a), C.Man{w, k})), rest)

def attacked(+n: Nat, +board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +s: U32) ->
    Implies(C.attacked(W.set(board, i, C.Man{w, k}), n, Bool.not(w), s), C.attacked(board, n, Bool.not(w), s)):
  match n board i:
    case _ Nil{} _: x => x
    case 0n _ <> _ 0n: x => x
    case 0n _ <> _ 1n+_: x => x
    case 1n++d _ <> _ 0n: step(d, board, i, w, k, s, attacked(d, board, i, w, k, s))
    case 1n++d _ <> _ 1n+_: step(d, board, i, w, k, s, attacked(d, board, i, w, k, s))

def not_king(+w: Bool, +k: C.KindOfMan, other: {C.is_king(k) == False{} : Bool}) ->
    {C.owns(~C.is_king, w, C.Man{w, k}) == False{} : Bool}:
  match w:
    case True{}: other
    case False{}: other

def king(+w: Bool, +k: C.KindOfMan, +x: C.Cell, +y: C.Cell, at: Changes(x, y, C.Man{w, k}), other: {C.is_king(k) == False{} : Bool}) ->
    Implies(C.owns(~C.is_king, w, y), C.owns(~C.is_king, w, x)):
  match at:
    case Inl{eq}:
      %Equal.sym(C.Cell, y, x, eq) : Implies(C.owns(~C.is_king, w, _), C.owns(~C.is_king, w, x))
      v => v
    case Inr{eq}:
      %Equal.sym(C.Cell, y, C.Man{w, k}, eq) : Implies(C.owns(~C.is_king, w, _), C.owns(~C.is_king, w, x))
      %Equal.sym(Bool, C.owns(~C.is_king, w, C.Man{w, k}), False{}, not_king(w, k, other)) : Implies(_, C.owns(~C.is_king, w, x))
      bad => Empty.absurd({C.owns(~C.is_king, w, x) == True{} : Bool}, Move.absurd_bool(bad))

def guarded(+d: Nat, +board: C.Board, +w: Bool, +s: U32) -> Bool:
  Bool.not(C.owns(~C.is_king, w, C.at(board, s))) || Bool.not(C.attacked(board, d, Bool.not(w), s))

def guarded_after(+d: Nat, +board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +s: U32, other: {C.is_king(k) == False{} : Bool}) ->
    Implies(guarded(d, board, w, s), guarded(d, W.set(board, i, C.Man{w, k}), w, s)):
  +t = W.set(board, i, C.Man{w, k})
  +x = C.owns(~C.is_king, w, C.at(board, s))
  +y = C.owns(~C.is_king, w, C.at(t, s))
  +a = C.attacked(board, d, Bool.not(w), s)
  +b = C.attacked(t, d, Bool.not(w), s)
  either(Bool.not(x), Bool.not(a), Bool.not(y), Bool.not(b),
    negative(y, x, king(w, k, C.at(board, s), C.at(t, s), edit(board, i, U32.to_nat(s), C.Man{w, k}), other)),
    negative(b, a, attacked(d, board, i, w, k, s)))

def safe(+n: Nat, +board: C.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +other: {C.is_king(k) == False{} : Bool}) ->
    Implies(C.king_safe(n, board, w), C.king_safe(n, W.set(board, i, C.Man{w, k}), w)):
  match n:
    case 0n: ok => ok
    case 1n++d:
      +s = U32.from_nat(d)
      +t = W.set(board, i, C.Man{w, k})
      both(guarded(64n, board, w, s), C.king_safe(d, board, w), guarded(64n, t, w, s), C.king_safe(d, t, w),
        guarded_after(64n, board, i, w, k, s, other), safe(d, board, i, w, k, other))

# A king landing has one additional obligation. At the edited square
# we need the destination itself to be clear of enemy attacks.
def shifted(+x: C.Cell, +y: C.Cell, +i: Nat, +j: Nat,
            at: Either<&2, &2, {x == y : C.Cell}, {i == j : Nat}>) ->
    Either<&2, &2, {x == y : C.Cell}, {1n+i == 1n+j : Nat}>:
  match at:
    case Inl{eq}: Inl{eq}
    case Inr{eq}: Inr{Equal.cong(Nat, Nat, n => 1n+n, i, j, eq)}

def changed(+board: C.Board, +i: Nat, +j: Nat, +new: C.Cell) ->
    Either<&2, &2, {W.cell(W.set(board, i, new), j) == W.cell(board, j) : C.Cell}, {i == j : Nat}>:
  match board i j:
    case Nil{} _ _: Inl{{==}}
    case _ <> _ 0n 0n: Inr{{==}}
    case _ <> _ 0n 1n+_: Inl{{==}}
    case _ <> _ 1n+_ 0n: Inl{{==}}
    case _ <> +t 1n++p 1n++q:
      shifted(W.cell(W.set(t, p, new), q), W.cell(t, q), p, q, changed(t, p, q, new))

def land_if(+d: Nat, +board: C.Board, +b: U32, +w: Bool, +s: U32,
            at: Either<&2, &2, {C.at(C.put(board, b, C.Man{w, C.King{}}), s) == C.at(board, s) : C.Cell}, {U32.to_nat(b) == U32.to_nat(s) : Nat}>,
            free: {Bool.not(C.attacked(board, d, Bool.not(w), b)) == True{} : Bool}) ->
    Implies(guarded(d, board, w, s), guarded(d, C.put(board, b, C.Man{w, C.King{}}), w, s)):
  match at:
    case Inl{eq}:
      +i = U32.to_nat(b)
      +t = C.put(board, b, C.Man{w, C.King{}})
      +x = Bool.not(C.owns(~C.is_king, w, C.at(board, s)))
      +y = Bool.not(C.owns(~C.is_king, w, C.at(t, s)))
      +old = C.attacked(board, d, Bool.not(w), s)
      +now = C.attacked(t, d, Bool.not(w), s)
      back = negative(now, old, attacked(d, board, i, w, C.King{}, s))
      %Equal.sym(C.Cell, C.at(t, s), C.at(board, s), eq) : Implies(guarded(d, board, w, s), Bool.not(C.owns(~C.is_king, w, _)) || Bool.not(now))
      either(x, Bool.not(old), x, Bool.not(now), v => v, back)
    case Inr{eq}:
      +i = U32.to_nat(b)
      +t = C.put(board, b, C.Man{w, C.King{}})
      +y = Bool.not(C.owns(~C.is_king, w, C.at(t, s)))
      +old = C.attacked(board, d, Bool.not(w), s)
      +now = C.attacked(t, d, Bool.not(w), s)
      back = negative(now, old, attacked(d, board, i, w, C.King{}, s))
      ok = Equal.trans(Bool, Bool.not(old), Bool.not(C.attacked(board, d, Bool.not(w), b)), True{},
          Equal.cong(U32, Bool, a => Bool.not(C.attacked(board, d, Bool.not(w), a)), s, b, Equal.sym(U32, b, s, Index.same(b, s, eq))), free)
      _ => add(y, Bool.not(now), back(ok))

def royal(+n: Nat, +board: C.Board, +b: U32, +w: Bool,
          +free: {Bool.not(C.attacked(board, 64n, Bool.not(w), b)) == True{} : Bool}) ->
    Implies(C.king_safe(n, board, w), C.king_safe(n, C.put(board, b, C.Man{w, C.King{}}), w)):
  match n:
    case 0n: ok => ok
    case 1n++d:
      +s = U32.from_nat(d)
      +t = C.put(board, b, C.Man{w, C.King{}})
      both(guarded(64n, board, w, s), C.king_safe(d, board, w), guarded(64n, t, w, s), C.king_safe(d, t, w),
        land_if(64n, board, b, w, s, changed(board, U32.to_nat(b), U32.to_nat(s), C.Man{w, C.King{}}), free), royal(d, board, b, w, free))
