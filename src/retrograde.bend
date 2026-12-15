import Base
import ../laws/laws.bend as L
import ./three_man_edges.bend as D
import ./clock_profile.bend as P
import ./retrograde_masks.bend as Mask

# Place the mover bit below the three square fields. A single rook has at
# most one possible nonempty castling mask at any given placement.
def slot(+k: U32) -> U32:
  +turn = U32.and(U32.shrn(k, 19n), 1)
  flag = Bool.pick(U32, U32.is_ne(U32.and(k, 15728640), 0), 1048576, 0)
  U32.or(U32.shl(U32.and(k, 524287)), U32.or(turn, flag))

def links(xs: List<&2, D.Edge>, +k: U32, +n: U32, w: Mask.Work) -> Mask.Work:
  match xs:
    case Nil{}: Mask.seed(~Mask.grouped, k, n, w)
    case D.Fixed{L.Loss{}} <> _: Mask.label(~Mask.grouped, k, 1, w)
    case D.Fixed{L.Win{}} <> rest: links(rest, k, n, w)
    case D.Indexed{i} <> rest: links(rest, k, U32.inc(n), Mask.link(~Mask.grouped, k, slot(i), w))
    case _ <> rest: links(rest, k, U32.inc(n), w)

def vertex(k: U32, live: Bool, mate: Bool, xs: List<&2, D.Edge>, w: Mask.Work) -> Mask.Work:
  match live mate:
    case False{} False{}: w
    case False{} True{}: Mask.label(~Mask.grouped, slot(k), 2, w)
    case True{} _: links(xs, slot(k), 0, w)

def decode(+v: U32, win: Bool) -> P.Profile:
  match v win:
    case 0 _: P.Drawn{}
    case _ True{}: P.WinIn{U32.to_nat(U32.shr(U32.sub(v, 1)))}
    case _ False{}: P.LossIn{U32.to_nat(U32.shr(U32.sub(v, 2)))}

def profile(+v: U32) -> P.Profile: decode(Mask.code(v), U32.is_ne(U32.and(v, 1), 0))

def decoded(fetched: Array<U32> & U32) -> Array<U32> & P.Profile:
  (a, +v) = fetched
  (a, profile(v))

def get(a: Array<U32>, k: U32) -> Array<U32> & P.Profile:
  decoded(Array.get(U32, a, Mask.grouped(slot(k))))
