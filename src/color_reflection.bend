import Base

# Reflect ranks (a1 <-> a8) and exchange the armies. Files, including each
# rook's castling wing, are preserved. The side-to-move WDL stays the same.
def square(s: U32) -> U32: U32.xor(s, 56)

def target(s: U32) -> U32:
  match s:
    case 64: 64
    case other: square(other)

def rights(+r: U32) -> U32:
  U32.or(U32.shln(U32.and(r, 3), 2n), U32.and(U32.shrn(r, 2n), 3))

def field(+k: U32, shift: Nat) -> U32: U32.and(U32.shrn(k, shift), 63)

def kings(+k: U32) -> U32:
  U32.or(U32.xor(U32.and(k, 1), 1), U32.or(U32.shln(square(field(k, 7n)), 1n), U32.shln(square(field(k, 1n)), 7n)))

def mobile(+k: U32) -> U32:
  U32.or(kings(k), U32.shln(square(field(k, 13n)), 13n))
