import Base
import ../laws/move_rules.bend as C
import ./occupied_squares.bend as S
import ./board_attacks.bend as A

def threatens(enemy: Bool, b: C.Board, color: Bool, k: C.KindOfMan, s: U32, target: U32) -> Bool:
  match enemy:
    case False{}: False{}
    case True{}: A.attacks(b, color, k, s, target)

def attacked(xs: S.Men, +b: C.Board, +who: Bool, +target: U32) -> Bool:
  match xs:
    case Nil{}: False{}
    case S.Man{s, +color, k} <> rest:
      threatens(Bool.not(Bool.xor(color, who)), b, color, k, s, target) || attacked(rest, b, who, target)

def threat_exact(+enemy: Bool, +b: C.Board, +color: Bool, +k: C.KindOfMan, +s: U32, +target: U32) ->
    {threatens(enemy, b, color, k, s, target) == enemy && C.attacks_from(b, color, k, s, target) : Bool}:
  match enemy:
    case False{}: {==}
    case True{}: A.attacks_exact(b, color, k, s, target)

def attack_step(+c: C.Cell, +s: U32, +rest: S.Men, +b: C.Board, +who: Bool, +target: U32) ->
    {attacked(S.keep(c, s, rest), b, who, target) == C.attacker(b, who, s, target, c) || attacked(rest, b, who, target) : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+w, +k}:
      +enemy = Bool.not(Bool.xor(w, who))
      Equal.cong(Bool, Bool, v => v || attacked(rest, b, who, target), threatens(enemy, b, w, k, s, target),
        C.attacker(b, who, s, target, C.Man{w, k}), threat_exact(enemy, b, w, k, s, target))

def no_pieces(+sites: S.Sites) -> {S.gather(sites, [], []) == [] : S.Men}:
  match sites:
    case Nil{}: {==}
    case S.Site{_, _} <> +rest: no_pieces(rest)

def attacks_scanned(+n: Nat, +b: C.Board, +who: Bool, +target: U32) ->
    {attacked(S.gather(S.reference_sites(n), b, []), b, who, target) == C.attacked(b, n, who, target) : Bool}:
  match n b:
    case 0n Nil{}: {==}
    case 0n _ <> _: {==}
    case 1n++j Nil{}:
      +sites = S.reference_sites(j)
      Equal.cong(S.Men, Bool, xs => attacked(xs, [], who, target), S.gather(sites, [], []), [], no_pieces(sites))
    case 1n++j _ <> _:
      +s = U32.from_nat(j)
      +c = C.at(b, s)
      +rest = S.gather(S.reference_sites(j), b, [])
      %Equal.sym(Bool, attacked(S.keep(c, s, rest), b, who, target), C.attacker(b, who, s, target, c) || attacked(rest, b, who, target),
          attack_step(c, s, rest, b, who, target)) : {_ == C.attacked(b, 1n+j, who, target) : Bool}
      Equal.cong(Bool, Bool, v => C.attacker(b, who, s, target, c) || v, attacked(rest, b, who, target), C.attacked(b, j, who, target),
        attacks_scanned(j, b, who, target))

def all_attacks(+b: C.Board, +who: Bool, +target: U32) -> {attacked(S.occupied(b), b, who, target) == C.attacked(b, 64n, who, target) : Bool}:
  %Equal.sym(S.Men, S.occupied(b), S.gather(S.reference_sites(64n), b, []), S.occupied_exact(b)) :
    {attacked(_, b, who, target) == C.attacked(b, 64n, who, target) : Bool}
  attacks_scanned(64n, b, who, target)

def king_safe(ours: Bool, xs: S.Men, b: C.Board, w: Bool, s: U32) -> Bool:
  match ours:
    case False{}: True{}
    case True{}: Bool.not(attacked(xs, b, Bool.not(w), s))

def kings(xs: S.Men, +all: S.Men, +b: C.Board, +w: Bool) -> Bool:
  match xs:
    case Nil{}: True{}
    case S.Man{s, color, k} <> rest: king_safe(C.owns(~C.is_king, w, C.Man{color, k}), all, b, w, s) && kings(rest, all, b, w)

def safe(+b: C.Board, w: Bool) -> Bool:
  +xs = S.occupied(b)
  kings(xs, xs, b, w)

def king_exact(+ours: Bool, +b: C.Board, +w: Bool, +s: U32) ->
    {king_safe(ours, S.occupied(b), b, w, s) == Bool.not(ours) || Bool.not(C.attacked(b, 64n, Bool.not(w), s)) : Bool}:
  match ours:
    case False{}: {==}
    case True{}:
      Equal.cong(Bool, Bool, Bool.not, attacked(S.occupied(b), b, Bool.not(w), s), C.attacked(b, 64n, Bool.not(w), s), all_attacks(b, Bool.not(w), s))

def kings_step(+cell: C.Cell, +s: U32, +rest: S.Men, +b: C.Board, +w: Bool) ->
    {kings(S.keep(cell, s, rest), S.occupied(b), b, w) ==
     (Bool.not(C.owns(~C.is_king, w, cell)) || Bool.not(C.attacked(b, 64n, Bool.not(w), s))) && kings(rest, S.occupied(b), b, w) : Bool}:
  match cell:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}:
      +ours = C.owns(~C.is_king, w, C.Man{color, k})
      Equal.cong(Bool, Bool, v => v && kings(rest, S.occupied(b), b, w), king_safe(ours, S.occupied(b), b, w, s),
        Bool.not(ours) || Bool.not(C.attacked(b, 64n, Bool.not(w), s)), king_exact(ours, b, w, s))

def kings_scanned(+n: Nat, +b: C.Board, +w: Bool) ->
    {kings(S.gather(S.reference_sites(n), b, []), S.occupied(b), b, w) == C.king_safe(n, b, w) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +s = U32.from_nat(j)
      +cell = C.at(b, s)
      +rest = S.gather(S.reference_sites(j), b, [])
      +ok = Bool.not(C.owns(~C.is_king, w, cell)) || Bool.not(C.attacked(b, 64n, Bool.not(w), s))
      %Equal.sym(Bool, kings(S.keep(cell, s, rest), S.occupied(b), b, w), ok && kings(rest, S.occupied(b), b, w), kings_step(cell, s, rest, b, w)) :
        {_ == C.king_safe(1n+j, b, w) : Bool}
      Equal.cong(Bool, Bool, v => ok && v, kings(rest, S.occupied(b), b, w), C.king_safe(j, b, w), kings_scanned(j, b, w))

def safe_exact(+b: C.Board, +w: Bool) -> {safe(b, w) == C.king_safe(64n, b, w) : Bool}:
  %Equal.sym(S.Men, S.occupied(b), S.gather(S.reference_sites(64n), b, []), S.occupied_exact(b)) :
    {kings(_, S.occupied(b), b, w) == C.king_safe(64n, b, w) : Bool}
  kings_scanned(64n, b, w)
