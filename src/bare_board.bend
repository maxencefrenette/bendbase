import Base
import ../laws/move_rules.bend as C
import ../laws/material.bend as Material
import ./material_class.bend as M
import ./king_safety.bend as K

def empty_army() -> Material.Army: Material.Army{0n, 0n, 0n, 0n, 0n}
def material() -> M.Class: M.Versus{empty_army(), empty_army()}

def BareKind(k: C.KindOfMan) -> Data:
  match k:
    case C.King{}: Unit
    case _: Empty

def BareCell(c: C.Cell) -> Data:
  match c:
    case C.Vacant{}: Unit
    case C.Man{_, k}: BareKind(k)

def Bare(+board: C.Board) -> Data:
  match board:
    case Nil{}: Unit
    case h <> t: Sigma<&2, &2, BareCell(h), _ => Bare(t)>

def count_kind(k: C.KindOfMan, s: Material.Army) -> Nat:
  match k s:
    case C.Queen{} Material.Army{p, n, b, r, q}: q
    case C.Rook{} Material.Army{p, n, b, r, q}: r
    case C.Bishop{} Material.Army{p, n, b, r, q}: b
    case C.Knight{} Material.Army{p, n, b, r, q}: n
    case C.Pawn{} Material.Army{p, n, b, r, q}: p
    case C.King{} _: 0n

def Positive(n: Nat) -> Type:
  match n:
    case 0n: Empty
    case 1n+_: Unit

def impossible_army(+k: C.KindOfMan, +s: Material.Army, eq: {s == empty_army() : Material.Army}, has: Positive(count_kind(k, s))) ->
    Positive(count_kind(k, empty_army())):
  %eq : Positive(count_kind(k, _))
  has

def undo_add(+k: C.KindOfMan, +s: Material.Army, eq: {Material.add(k, s) == empty_army() : Material.Army}) ->
    BareKind(k) & {s == empty_army() : Material.Army}:
  match k s:
    case C.King{} Material.Army{p, n, b, r, q}: (Unit{}, eq)
    case C.Queen{} Material.Army{+p, +n, +b, +r, +q}:
      bad = impossible_army(C.Queen{}, Material.add(C.Queen{}, Material.Army{p, n, b, r, q}), eq, Unit{})
      Empty.absurd(BareKind(C.Queen{}) & {Material.Army{p, n, b, r, q} == empty_army() : Material.Army}, bad)
    case C.Rook{} Material.Army{+p, +n, +b, +r, +q}:
      bad = impossible_army(C.Rook{}, Material.add(C.Rook{}, Material.Army{p, n, b, r, q}), eq, Unit{})
      Empty.absurd(BareKind(C.Rook{}) & {Material.Army{p, n, b, r, q} == empty_army() : Material.Army}, bad)
    case C.Bishop{} Material.Army{+p, +n, +b, +r, +q}:
      bad = impossible_army(C.Bishop{}, Material.add(C.Bishop{}, Material.Army{p, n, b, r, q}), eq, Unit{})
      Empty.absurd(BareKind(C.Bishop{}) & {Material.Army{p, n, b, r, q} == empty_army() : Material.Army}, bad)
    case C.Knight{} Material.Army{+p, +n, +b, +r, +q}:
      bad = impossible_army(C.Knight{}, Material.add(C.Knight{}, Material.Army{p, n, b, r, q}), eq, Unit{})
      Empty.absurd(BareKind(C.Knight{}) & {Material.Army{p, n, b, r, q} == empty_army() : Material.Army}, bad)
    case C.Pawn{} Material.Army{+p, +n, +b, +r, +q}:
      bad = impossible_army(C.Pawn{}, Material.add(C.Pawn{}, Material.Army{p, n, b, r, q}), eq, Unit{})
      Empty.absurd(BareKind(C.Pawn{}) & {Material.Army{p, n, b, r, q} == empty_army() : Material.Army}, bad)

def unpack(-A: Type, -B: Type, -R: Type, pair: A & B, use: A -> B -> R) -> R:
  match pair:
    case (a, b): use(a, b)

def from_counts(+board: C.Board, w: {Material.army(board, True{}) == empty_army() : Material.Army},
                b: {Material.army(board, False{}) == empty_army() : Material.Army}) -> Bare(board):
  match board:
    case Nil{}: Unit{}
    case C.Vacant{} <> +rest: (Unit{}, from_counts(rest, w, b))
    case C.Man{True{}, +k} <> +rest:
      unpack(BareKind(k), {Material.army(rest, True{}) == empty_army() : Material.Army}, Bare(C.Man{True{}, k} <> rest),
        undo_add(k, Material.army(rest, True{}), w), head => tail => (head, from_counts(rest, tail, b)))
    case C.Man{False{}, +k} <> +rest:
      unpack(BareKind(k), {Material.army(rest, False{}) == empty_army() : Material.Army}, Bare(C.Man{False{}, k} <> rest),
        undo_add(k, Material.army(rest, False{}), b), head => tail => (head, from_counts(rest, w, tail)))

def army_pair(c: M.Class) -> Type:
  match c:
    case M.Versus{a, b}: {a == empty_army() : Material.Army} & {b == empty_army() : Material.Army}

def unorient(+swap: Bool, +w: Material.Army, +b: Material.Army, proof: army_pair(M.orient(swap, w, b))) ->
    {w == empty_army() : Material.Army} & {b == empty_army() : Material.Army}:
  match swap:
    case False{}: proof
    case True{}:
      (bp, wp) = proof
      (wp, bp)

def class_empty(+c: M.Class, eq: {material() == c : M.Class}) -> army_pair(c):
  %eq : army_pair(_)
  ({==}, {==})

def from_class(+board: C.Board, eq: {M.class_of(board) == material() : M.Class}) -> Bare(board):
  +w = Material.army(board, True{})
  +b = Material.army(board, False{})
  ordered = Equal.sym(M.Class, M.class_of(board), material(), eq)
  pair = class_empty(M.class_of(board), ordered)
  unpack({w == empty_army() : Material.Army}, {b == empty_army() : Material.Army}, Bare(board),
         unorient(Cmp.is_lt(M.order(w, b)), w, b, pair), wp => bp => from_counts(board, wp, bp))

def lookup(+board: C.Board, +i: Nat, bare: Bare(board)) -> BareCell(C.get_cell(List.get(&2, C.Cell, board, i))):
  match board i:
    case Nil{} _: Unit{}
    case h <> t 0n:
      (head, tail) = bare
      head
    case h <> +t 1n+i:
      (head, tail) = bare
      lookup(t, i, tail)

def write(+board: C.Board, +i: Nat, +c: C.Cell, bare: Bare(board), cell: BareCell(c)) ->
    Bare(List.set(&2, C.Cell, board, i, c)):
  match board i:
    case Nil{} _: Unit{}
    case h <> t 0n:
      (head, tail) = bare
      (cell, tail)
    case h <> +t 1n+i:
      (head, tail) = bare
      (head, write(t, i, c, tail, cell))

# Enumerate the indices used by the reference scans, retaining evidence
# that each index denotes the corresponding U32 board square.
def Indices(n: Nat, +bound: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n++p:
      Sigma<&2, &2, K.Index(bound), i =>
        Sigma<&2, &2, {K.square(bound, i) == U32.from_nat(p) : U32}, _ => Indices(p, bound)>>

def lift_indices(+n: Nat, +bound: Nat, xs: Indices(n, bound)) -> Indices(n, 1n+bound):
  match n:
    case 0n: Unit{}
    case 1n++p:
      (i, eq, tail) = xs
      (Some{i}, eq, lift_indices(p, bound, tail))

def indices(+n: Nat) -> Indices(n, n):
  match n:
    case 0n: Unit{}
    case 1n++p: (None{}, {==}, lift_indices(p, p, indices(p)))

# If the opposing king is safe, it cannot attack the side-to-move king.
def reverse_attack(+board: C.Board, +w: Bool, +a: K.Index(64n), +b: K.Index(64n),
                   mover: {C.at(board, K.square(64n, a)) == C.Man{w, C.King{}} : C.Cell},
                   +other: {C.at(board, K.square(64n, b)) == C.Man{Bool.not(w), C.King{}} : C.Cell},
                   safe: {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}) ->
    {K.attacker_at(board, Bool.not(w), K.square(64n, b), K.square(64n, a)) == False{} : Bool}:
  match w:
    case True{}:
      %Equal.sym(C.Cell, C.at(board, K.square(64n, b)), C.Man{False{}, C.King{}}, other) :
        {C.attacker(board, False{}, K.square(64n, b), K.square(64n, a), _) == False{} : Bool}
      %K.attack_symmetric(K.square(64n, a), K.square(64n, b)) : {_ == False{} : Bool}
      K.apart(board, True{}, a, b, mover, other, safe)
    case False{}:
      %Equal.sym(C.Cell, C.at(board, K.square(64n, b)), C.Man{True{}, C.King{}}, other) :
        {C.attacker(board, True{}, K.square(64n, b), K.square(64n, a), _) == False{} : Bool}
      %K.attack_symmetric(K.square(64n, a), K.square(64n, b)) : {_ == False{} : Bool}
      K.apart(board, False{}, a, b, mover, other, safe)

def king_id(+k: C.KindOfMan, bare: BareKind(k)) -> {k == C.King{} : C.KindOfMan}:
  match k:
    case C.King{}: {==}
    case C.Pawn{}:
      match bare:
    case C.Rook{}:
      match bare:
    case C.Queen{}:
      match bare:
    case C.Bishop{}:
      match bare:
    case C.Knight{}:
      match bare:

def one_king(+board: C.Board, +w: Bool, +a: K.Index(64n), +b: K.Index(64n), +color: Bool,
             mover: {C.at(board, K.square(64n, a)) == C.Man{w, C.King{}} : C.Cell},
             other: {C.at(board, K.square(64n, b)) == C.Man{color, C.King{}} : C.Cell},
             safe: {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}) ->
    {K.attacker_at(board, Bool.not(w), K.square(64n, b), K.square(64n, a)) == False{} : Bool}:
  match w color:
    case True{} False{}: reverse_attack(board, True{}, a, b, mover, other, safe)
    case False{} True{}: reverse_attack(board, False{}, a, b, mover, other, safe)
    case True{} True{}:
      %Equal.sym(C.Cell, C.at(board, K.square(64n, b)), C.Man{True{}, C.King{}}, other) :
        {C.attacker(board, False{}, K.square(64n, b), K.square(64n, a), _) == False{} : Bool}
      {==}
    case False{} False{}:
      %Equal.sym(C.Cell, C.at(board, K.square(64n, b)), C.Man{False{}, C.King{}}, other) :
        {C.attacker(board, True{}, K.square(64n, b), K.square(64n, a), _) == False{} : Bool}
      {==}

def one_square(+board: C.Board, +w: Bool, +a: K.Index(64n), +b: K.Index(64n), +c: C.Cell,
               mover: {C.at(board, K.square(64n, a)) == C.Man{w, C.King{}} : C.Cell},
               occupant: {C.at(board, K.square(64n, b)) == c : C.Cell},
               bare: BareCell(c), safe: {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}) ->
    {K.attacker_at(board, Bool.not(w), K.square(64n, b), K.square(64n, a)) == False{} : Bool}:
  match c:
    case C.Vacant{}:
      %Equal.sym(C.Cell, C.at(board, K.square(64n, b)), C.Vacant{}, occupant) :
        {C.attacker(board, Bool.not(w), K.square(64n, b), K.square(64n, a), _) == False{} : Bool}
      {==}
    case C.Man{+color, +k}:
      king = Equal.cong(C.KindOfMan, C.Cell, x => C.Man{color, x}, k, C.King{}, king_id(k, bare))
      one_king(board, w, a, b, color, mover, Equal.trans(C.Cell, C.at(board, K.square(64n, b)), c, C.Man{color, C.King{}}, occupant, king), safe)

def or_false(+a: Bool, +b: Bool, p: {a == False{} : Bool}, q: {b == False{} : Bool}) -> {a || b == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, p) : {_ || b == False{} : Bool}
  q

def attacks_none(+n: Nat, scan: Indices(n, 64n), +head: C.Cell, +cells: C.Board, +w: Bool, +a: K.Index(64n),
                 +mover: {C.at(head <> cells, K.square(64n, a)) == C.Man{w, C.King{}} : C.Cell},
                 +bare: Bare(head <> cells), +safe: {C.king_safe(64n, head <> cells, Bool.not(w)) == True{} : Bool}) ->
    {C.attacked(head <> cells, n, Bool.not(w), K.square(64n, a)) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++p:
      (+b, eq, tail) = scan
      %eq : {K.attacker_at(head <> cells, Bool.not(w), _, K.square(64n, a)) ||
             C.attacked(head <> cells, p, Bool.not(w), K.square(64n, a)) == False{} : Bool}
      or_false(K.attacker_at(head <> cells, Bool.not(w), K.square(64n, b), K.square(64n, a)),
               C.attacked(head <> cells, p, Bool.not(w), K.square(64n, a)),
               one_square(head <> cells, w, a, b, C.at(head <> cells, K.square(64n, b)), mover, {==},
                          lookup(head <> cells, U32.to_nat(K.square(64n, b)), bare), safe),
               attacks_none(p, tail, head, cells, w, a, mover, bare, safe))

def king_unattacked(+board: C.Board, +w: Bool, +a: K.Index(64n),
                    mover: {C.at(board, K.square(64n, a)) == C.Man{w, C.King{}} : C.Cell},
                    bare: Bare(board), safe: {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}) ->
    {C.attacked(board, 64n, Bool.not(w), K.square(64n, a)) == False{} : Bool}:
  match board:
    case Nil{}: {==}
    case cell <> tail: attacks_none(64n, indices(64n), cell, tail, w, a, mover, bare, safe)

def not_false(+x: Bool, p: {x == False{} : Bool}) -> {Bool.not(x) == True{} : Bool}:
  %Equal.sym(Bool, x, False{}, p) : {Bool.not(_) == True{} : Bool}
  {==}

def square_by_color(+board: C.Board, +w: Bool, +a: K.Index(64n), +c: C.Cell,
                    occupant: {C.at(board, K.square(64n, a)) == c : C.Cell},
                    bare_cell: BareCell(c), bare: Bare(board), safe: {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}) ->
    {Bool.not(C.owns(~C.is_king, w, c)) || Bool.not(C.attacked(board, 64n, Bool.not(w), K.square(64n, a))) == True{} : Bool}:
  match w c:
    case _ C.Vacant{}: {==}
    case False{} C.Man{True{}, k}: {==}
    case True{} C.Man{False{}, k}: {==}
    case True{} C.Man{True{}, C.King{}}:
      not_false(C.attacked(board, 64n, False{}, K.square(64n, a)), king_unattacked(board, True{}, a, occupant, bare, safe))
    case False{} C.Man{False{}, C.King{}}:
      not_false(C.attacked(board, 64n, True{}, K.square(64n, a)), king_unattacked(board, False{}, a, occupant, bare, safe))
    case _ C.Man{_, C.Pawn{}}:
      match bare_cell:
    case _ C.Man{_, C.Rook{}}:
      match bare_cell:
    case _ C.Man{_, C.Queen{}}:
      match bare_cell:
    case _ C.Man{_, C.Bishop{}}:
      match bare_cell:
    case _ C.Man{_, C.Knight{}}:
      match bare_cell:

def own_safe(+board: C.Board, +w: Bool, +a: K.Index(64n), +c: C.Cell,
             +occupant: {C.at(board, K.square(64n, a)) == c : C.Cell},
             bare_cell: BareCell(c), bare: Bare(board), safe: {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}) ->
    {K.clear_square(board, w, K.square(64n, a)) == True{} : Bool}:
  %Equal.sym(C.Cell, C.at(board, K.square(64n, a)), c, occupant) :
    {Bool.not(C.owns(~C.is_king, w, _)) || Bool.not(C.attacked(board, 64n, Bool.not(w), K.square(64n, a))) == True{} : Bool}
  square_by_color(board, w, a, c, occupant, bare_cell, bare, safe)

def both_true(+a: Bool, +b: Bool, p: {a == True{} : Bool}, q: {b == True{} : Bool}) -> {a && b == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, p) : {_ && b == True{} : Bool}
  q

def safe_scan(+n: Nat, scan: Indices(n, 64n), +board: C.Board, +w: Bool, +bare: Bare(board),
              +safe: {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}) -> {C.king_safe(n, board, w) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++p:
      (+a, eq, tail) = scan
      %eq : {K.clear_square(board, w, _) && C.king_safe(p, board, w) == True{} : Bool}
      both_true(K.clear_square(board, w, K.square(64n, a)), C.king_safe(p, board, w),
        own_safe(board, w, a, C.at(board, K.square(64n, a)), {==}, lookup(board, U32.to_nat(K.square(64n, a)), bare), bare, safe),
        safe_scan(p, tail, board, w, bare, safe))
