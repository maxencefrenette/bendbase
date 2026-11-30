import Base
import ../laws/move_rules.bend as C

type Man is Data:
  Man{square: U32, white: Bool, kind: C.KindOfMan}

def Men() -> Data: List<&2, Man>

def keep(c: C.Cell, s: U32, rest: Men) -> Men:
  match c:
    case C.Vacant{}: rest
    case C.Man{w, k}: Man{s, w, k} <> rest

# Read each board cell once. The reference enumerates squares in descending order.
def collect(n: Nat, +s: U32, b: C.Board, acc: Men) -> Men:
  match n b:
    case 0n _: acc
    case 1n+_ Nil{}: acc
    case 1n+j c <> tail: collect(j, U32.inc(s), tail, keep(c, s, acc))

def occupied(b: C.Board) -> Men: collect(64n, 0, b, [])

# Separate square numbers from list offsets so the bounded U32 conversion
# can be checked once for the whole board, independently of its contents.
type Site is Data:
  Site{square: U32, offset: Nat}

def Sites() -> Data: List<&2, Site>

def reference_sites(n: Nat) -> Sites:
  match n:
    case 0n: []
    case 1n++j:
      +s = U32.from_nat(j)
      Site{s, U32.to_nat(s)} <> reference_sites(j)

def offset(n: Nat, s: U32) -> U32:
  match n:
    case 0n: s
    case 1n+j: offset(j, U32.inc(s))

def numbered(n: Nat, +start: U32) -> Sites:
  match n:
    case 0n: []
    case 1n++j: Site{offset(j, start), j} <> numbered(j, start)

def gather(sites: Sites, +b: C.Board, acc: Men) -> Men:
  match sites:
    case Nil{}: acc
    case Site{s, i} <> rest: keep(C.get_cell(List.get(&2, C.Cell, b, i)), s, gather(rest, b, acc))

def empty(+n: Nat, +s: U32, +acc: Men) -> {gather(numbered(n, s), [], acc) == acc : Men}:
  match n:
    case 0n: {==}
    case 1n++j: empty(j, s, acc)

def first(+n: Nat, +s: U32, +c: C.Cell, +b: C.Board, +acc: Men) ->
    {gather(numbered(1n+n, s), c <> b, acc) == gather(numbered(n, U32.inc(s)), b, keep(c, s, acc)) : Men}:
  match n:
    case 0n: {==}
    case 1n++j:
      +next = U32.inc(s)
      +head = C.get_cell(List.get(&2, C.Cell, b, j))
      Equal.cong(Men, Men, rest => keep(head, offset(j, next), rest),
        gather(numbered(1n+j, s), c <> b, acc), gather(numbered(j, next), b, keep(c, s, acc)), first(j, s, c, b, acc))

def collected(+n: Nat, +s: U32, +b: C.Board, +acc: Men) ->
    {collect(n, s, b, acc) == gather(numbered(n, s), b, acc) : Men}:
  match n b:
    case 0n _: {==}
    case 1n++j Nil{}: Equal.sym(Men, gather(numbered(1n+j, s), [], acc), acc, empty(1n+j, s, acc))
    case 1n++j +c <> +tail:
      +next = U32.inc(s)
      +rest = keep(c, s, acc)
      %Equal.sym(Men, gather(numbered(1n+j, s), c <> tail, acc), gather(numbered(j, next), tail, rest), first(j, s, c, tail, acc)) :
        {collect(j, next, tail, rest) == _ : Men}
      collected(j, next, tail, rest)

def board_sites() -> {numbered(64n, 0) == reference_sites(64n) : Sites}: {==}

def occupied_exact(+b: C.Board) -> {occupied(b) == gather(reference_sites(64n), b, []) : Men}:
  %board_sites() : {occupied(b) == gather(_, b, []) : Men}
  collected(64n, 0, b, [])
