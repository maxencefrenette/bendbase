import Base
import ../laws/material.bend as Material
import ./material_class.bend as M
import ./four_man_material.bend as A
import ./bare_board.bend as B
import ./material_weight.bend as W
import ./kvk_move.bend as Move

# These are the sizes handled by the zero-, one- and two-extra-man tables.
def small_size(n: Nat) -> Bool: (n <= 4n : Nat)

# Read the two armies in piece order, removing one non-king at a time.
type Removal is Data:
  Empty{}
  Take{first_side: Bool, piece: A.Partner, rest: M.Class}

def remove(c: M.Class) -> Removal:
  match c:
    case M.Versus{Material.Army{p, n, b, r, 1n+q}, other}: Take{True{}, A.Officer{A.Queen{}}, M.Versus{Material.Army{p, n, b, r, q}, other}}
    case M.Versus{Material.Army{p, n, b, 1n+r, 0n}, other}: Take{True{}, A.Officer{A.Rook{}}, M.Versus{Material.Army{p, n, b, r, 0n}, other}}
    case M.Versus{Material.Army{p, n, 1n+b, 0n, 0n}, other}: Take{True{}, A.Officer{A.Bishop{}}, M.Versus{Material.Army{p, n, b, 0n, 0n}, other}}
    case M.Versus{Material.Army{p, 1n+n, 0n, 0n, 0n}, other}: Take{True{}, A.Officer{A.Knight{}}, M.Versus{Material.Army{p, n, 0n, 0n, 0n}, other}}
    case M.Versus{Material.Army{1n+p, 0n, 0n, 0n, 0n}, other}: Take{True{}, A.Pawn{}, M.Versus{Material.Army{p, 0n, 0n, 0n, 0n}, other}}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, b, r, 1n+q}}: Take{False{}, A.Officer{A.Queen{}}, M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, b, r, q}}}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, b, 1n+r, 0n}}: Take{False{}, A.Officer{A.Rook{}}, M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, b, r, 0n}}}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, 1n+b, 0n, 0n}}: Take{False{}, A.Officer{A.Bishop{}}, M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, b, 0n, 0n}}}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, 1n+n, 0n, 0n, 0n}}: Take{False{}, A.Officer{A.Knight{}}, M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, 0n, 0n, 0n}}}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{1n+p, 0n, 0n, 0n, 0n}}: Take{False{}, A.Pawn{}, M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, 0n, 0n, 0n, 0n}}}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{0n, 0n, 0n, 0n, 0n}}: Empty{}

def put(first: Bool, x: A.Partner, c: M.Class) -> M.Class:
  match first c:
    case True{} M.Versus{a, b}: M.Versus{Material.add(A.companion(x), a), b}
    case False{} M.Versus{a, b}: M.Versus{a, Material.add(A.companion(x), b)}

def restore(r: Removal) -> M.Class:
  match r:
    case Empty{}: B.material()
    case Take{w, x, rest}: put(w, x, rest)

def restored(+c: M.Class) -> {restore(remove(c)) == c : M.Class}:
  match c:
    case M.Versus{Material.Army{p, n, b, r, 1n+q}, other}: {==}
    case M.Versus{Material.Army{p, n, b, 1n+r, 0n}, other}: {==}
    case M.Versus{Material.Army{p, n, 1n+b, 0n, 0n}, other}: {==}
    case M.Versus{Material.Army{p, 1n+n, 0n, 0n, 0n}, other}: {==}
    case M.Versus{Material.Army{1n+p, 0n, 0n, 0n, 0n}, other}: {==}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, b, r, 1n+q}}: {==}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, b, 1n+r, 0n}}: {==}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, n, 1n+b, 0n, 0n}}: {==}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{p, 1n+n, 0n, 0n, 0n}}: {==}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{1n+p, 0n, 0n, 0n, 0n}}: {==}
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{0n, 0n, 0n, 0n, 0n}}: {==}

type Men is Data:
  Bare{}
  One{first: Bool, piece: A.Partner}
  Two{first: Bool, piece: A.Partner, second: Bool, other: A.Partner}

def second(w: Bool, x: A.Partner, r: Removal) -> Men:
  match r:
    case Empty{}: One{w, x}
    case Take{v, y, _}: Two{w, x, v, y}

def men(r: Removal) -> Men:
  match r:
    case Empty{}: Bare{}
    case Take{w, x, c}: second(w, x, remove(c))

def raw(m: Men) -> M.Class:
  match m:
    case Bare{}: B.material()
    case One{w, x}: put(w, x, B.material())
    case Two{w, x, v, y}: put(w, x, put(v, y, B.material()))

def single(x: A.Partner) -> A.Family:
  match x:
    case A.Officer{p}: A.Three{p}
    case A.Pawn{}: A.Pawns{A.LonePawn{}}

def with_pawn(allied: Bool, x: A.Partner) -> A.Family:
  match allied:
    case True{}: A.Pawns{A.Allied{x}}
    case False{}: A.Pawns{A.Opposed{x}}

def pair(allied: Bool, x: A.Partner, y: A.Partner) -> A.Family:
  match x y:
    case A.Officer{a} A.Officer{b}: A.Four{A.pairing(allied, a, b)}
    case A.Pawn{} y: with_pawn(allied, y)
    case x A.Pawn{}: with_pawn(allied, x)

def select(m: Men) -> A.Family:
  match m:
    case Bare{}: A.Kings{}
    case One{_, x}: single(x)
    case Two{w, x, v, y}: pair(Bool.not(Bool.xor(w, v)), x, y)

def family(c: M.Class) -> A.Family:
  select(men(remove(c)))

def extra_added(+x: A.Partner, +s: Material.Army) -> {Material.extras(Material.add(A.companion(x), s)) == 1n+Material.extras(s) : Nat}:
  match x s:
    case A.Officer{A.Queen{}} Material.Army{_, _, _, _, _}: {==}
    case A.Officer{A.Rook{}} Material.Army{+p, +n, +b, +r, +q}:
      Equal.cong(Nat, Nat, v => (v + b + n + p : Nat), Nat.add(q, 1n+r), 1n+Nat.add(q, r), W.succ_right(q, r))
    case A.Officer{A.Bishop{}} Material.Army{+p, +n, +b, +r, +q}:
      +qr = Nat.add(q, r)
      Equal.cong(Nat, Nat, v => (v + n + p : Nat), Nat.add(qr, 1n+b), 1n+Nat.add(qr, b), W.succ_right(qr, b))
    case A.Officer{A.Knight{}} Material.Army{+p, +n, +b, +r, +q}:
      +qrb = (q + r + b : Nat)
      Equal.cong(Nat, Nat, v => Nat.add(v, p), Nat.add(qrb, 1n+n), 1n+Nat.add(qrb, n), W.succ_right(qrb, n))
    case A.Pawn{} Material.Army{+p, +n, +b, +r, +q}: W.succ_right((q + r + b + n : Nat), p)

def counted(+w: Bool, +x: A.Partner, +c: M.Class) -> {M.piece_count(put(w, x, c)) == 1n+M.piece_count(c) : Nat}:
  match w c:
    case True{} M.Versus{+a, +b}:
      Equal.cong(Nat, Nat, i => 2n+Nat.add(i, Material.extras(b)), Material.extras(Material.add(A.companion(x), a)), 1n+Material.extras(a), extra_added(x, a))
    case False{} M.Versus{+a, +b}:
      %Equal.sym(Nat, Material.extras(Material.add(A.companion(x), b)), 1n+Material.extras(b), extra_added(x, b)) :
        {2n+Nat.add(Material.extras(a), _) == 3n+Nat.add(Material.extras(a), Material.extras(b)) : Nat}
      Equal.cong(Nat, Nat, i => 2n+i, Nat.add(Material.extras(a), 1n+Material.extras(b)), 1n+Nat.add(Material.extras(a), Material.extras(b)), W.succ_right(Material.extras(a), Material.extras(b)))

# Each removal spends one slot from the original piece-count bound.
def after_put(+used: Nat, +w: Bool, +x: A.Partner, +c: M.Class,
    size: {small_size(Nat.add(used, M.piece_count(put(w, x, c)))) == True{} : Bool}) ->
    {small_size(Nat.add(used, 1n+M.piece_count(c))) == True{} : Bool}:
  %counted(w, x, c) : {small_size(Nat.add(used, _)) == True{} : Bool}
  size

def removal_size(+used: Nat, +c: M.Class, size: {small_size(Nat.add(used, M.piece_count(c))) == True{} : Bool}) ->
    {small_size(Nat.add(used, M.piece_count(restore(remove(c))))) == True{} : Bool}:
  %Equal.sym(M.Class, restore(remove(c)), c, restored(c)) : {small_size(Nat.add(used, M.piece_count(_))) == True{} : Bool}
  size

def too_many(+c: M.Class, impossible: {small_size(3n+M.piece_count(c)) == True{} : Bool}) -> Empty:
  match c:
    case M.Versus{a, b}: Move.absurd_bool(impossible)

def no_third(+r: Removal, room: {small_size(2n+M.piece_count(restore(r))) == True{} : Bool}) -> {B.material() == restore(r) : M.Class}:
  match r:
    case Empty{}: {==}
    case Take{+w, +x, +c}:
      Empty.absurd({B.material() == put(w, x, c) : M.Class}, too_many(c, after_put(2n, w, x, c, room)))

def exhausted(+c: M.Class, room: {small_size(2n+M.piece_count(c)) == True{} : Bool}) -> {B.material() == c : M.Class}:
  %restored(c) : {B.material() == _ : M.Class}
  no_third(remove(c), removal_size(2n, c, room))

def second_exact(+w: Bool, +x: A.Partner, +r: Removal, room: {small_size(1n+M.piece_count(restore(r))) == True{} : Bool}) ->
    {raw(second(w, x, r)) == put(w, x, restore(r)) : M.Class}:
  match r:
    case Empty{}: {==}
    case Take{+v, +y, +c}:
      fits = after_put(1n, v, y, c, room)
      Equal.cong(M.Class, M.Class, t => put(w, x, put(v, y, t)), B.material(), c, exhausted(c, fits))

def men_exact(+r: Removal, room: {small_size(M.piece_count(restore(r))) == True{} : Bool}) ->
    {raw(men(r)) == restore(r) : M.Class}:
  match r:
    case Empty{}: {==}
    case Take{+w, +x, +c}:
      %restored(c) : {raw(second(w, x, remove(c))) == put(w, x, _) : M.Class}
      second_exact(w, x, remove(c), removal_size(1n, c, after_put(0n, w, x, c, room)))

# Enumerate the five kinds and both colors in the proof of normalization.
# The runtime selector above dispatches by the pieces it actually removes.
def Domain(+m: Men) -> Data:
  {M.canonical(raw(m)) == A.domain(select(m)) : M.Class}

def each_kind(-P: @+x:A.Partner -> Data, +x: A.Partner,
              queen: P(A.Officer{A.Queen{}}), rook: P(A.Officer{A.Rook{}}), bishop: P(A.Officer{A.Bishop{}}),
              knight: P(A.Officer{A.Knight{}}), pawn: P(A.Pawn{})) -> P(x):
  match x:
    case A.Officer{A.Queen{}}: queen
    case A.Officer{A.Rook{}}: rook
    case A.Officer{A.Bishop{}}: bishop
    case A.Officer{A.Knight{}}: knight
    case A.Pawn{}: pawn

def one_domain(+w: Bool, +x: A.Partner) -> Domain(One{w, x}):
  match w:
    case False{}: each_kind(y => Domain(One{False{}, y}), x, {==}, {==}, {==}, {==}, {==})
    case True{}: each_kind(y => Domain(One{True{}, y}), x, {==}, {==}, {==}, {==}, {==})

type ColorAssignments is Data:
  ColorAssignments{ww: M.Class, wb: M.Class, bw: M.Class, bb: M.Class}

def colors(~f: Men -> M.Class, +x: A.Partner, +y: A.Partner) -> ColorAssignments:
  ColorAssignments{f(Two{True{}, x, True{}, y}), f(Two{True{}, x, False{}, y}),
         f(Two{False{}, x, True{}, y}), f(Two{False{}, x, False{}, y})}

def raw_class(m: Men) -> M.Class:
  M.canonical(raw(m))

def table_class(m: Men) -> M.Class:
  A.domain(select(m))

def AllColors(+x: A.Partner, +y: A.Partner) -> Data:
  {colors(~raw_class, x, y) == colors(~table_class, x, y) : ColorAssignments}

def pair_colors(+x: A.Partner, +y: A.Partner) -> AllColors(x, y):
  match x:
    case A.Officer{A.Queen{}}: each_kind(z => AllColors(A.Officer{A.Queen{}}, z), y, {==}, {==}, {==}, {==}, {==})
    case A.Officer{A.Rook{}}: each_kind(z => AllColors(A.Officer{A.Rook{}}, z), y, {==}, {==}, {==}, {==}, {==})
    case A.Officer{A.Bishop{}}: each_kind(z => AllColors(A.Officer{A.Bishop{}}, z), y, {==}, {==}, {==}, {==}, {==})
    case A.Officer{A.Knight{}}: each_kind(z => AllColors(A.Officer{A.Knight{}}, z), y, {==}, {==}, {==}, {==}, {==})
    case A.Pawn{}: each_kind(z => AllColors(A.Pawn{}, z), y, {==}, {==}, {==}, {==}, {==})

def color(w: Bool, v: Bool, cases: ColorAssignments) -> M.Class:
  match w v cases:
    case True{} True{} ColorAssignments{c, _, _, _}: c
    case True{} False{} ColorAssignments{_, c, _, _}: c
    case False{} True{} ColorAssignments{_, _, c, _}: c
    case False{} False{} ColorAssignments{_, _, _, c}: c

def at_colors(~f: Men -> M.Class, +w: Bool, +x: A.Partner, +v: Bool, +y: A.Partner) -> {color(w, v, colors(~f, x, y)) == f(Two{w, x, v, y}) : M.Class}:
  match w v:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def normalized(+m: Men) -> Domain(m):
  match m:
    case Bare{}: {==}
    case One{+w, +x}: one_domain(w, x)
    case Two{+w, +x, +v, +y}:
      %at_colors(~raw_class, w, x, v, y) : {_ == table_class(Two{w, x, v, y}) : M.Class}
      %at_colors(~table_class, w, x, v, y) : {color(w, v, colors(~raw_class, x, y)) == _ : M.Class}
      Equal.cong(ColorAssignments, M.Class, color(w, v), colors(~raw_class, x, y), colors(~table_class, x, y), pair_colors(x, y))

def classified(+c: M.Class, room: {small_size(M.piece_count(c)) == True{} : Bool}) -> {M.canonical(c) == A.domain(family(c)) : M.Class}:
  +r = remove(c)
  encoded = Equal.trans(M.Class, raw(men(r)), restore(r), c, men_exact(r, removal_size(0n, c, room)), restored(c))
  %encoded : {M.canonical(_) == A.domain(select(men(r))) : M.Class}
  normalized(men(r))
