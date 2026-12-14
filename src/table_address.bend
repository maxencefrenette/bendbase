import Base

# A ten-man board uses up to 61 bits. A castling table adds four rights bits.
type Key is Data:
  Words{lo: U32, hi: U32, top: U32}

def small(x: U32) -> Key: Words{x, 0, 0}
def zero() -> Key: small(0)
def one() -> Key: small(1)

def low(k: Key) -> U32:
  match k:
    case Words{lo, _, _}: lo

def odd(k: Key) -> Bool: U32.is_ne(U32.and(low(k), 1), 0)

def half(k: Key) -> Key:
  match k:
    case Words{lo, 0, 0}: small(U32.shr(lo))
    case Words{lo, +hi, +top}:
      Words{U32.or(U32.shr(lo), U32.shln(hi, 31n)), U32.or(U32.shr(hi), U32.shln(top, 31n)), U32.shr(top)}

def double(k: Key) -> Key:
  match k:
    case Words{+lo, +hi, top}:
      Words{U32.shl(lo), U32.or(U32.shl(hi), U32.shrn(lo, 31n)), U32.or(U32.shl(top), U32.shrn(hi, 31n))}

def combine(a: Key, b: Key) -> Key:
  match a b:
    case Words{x, y, z} Words{p, q, r}: Words{U32.or(x, p), U32.or(y, q), U32.or(z, r)}

def with_rights(k: Key, rights: U32) -> Key:
  match k:
    case Words{+lo, +hi, top}:
      Words{U32.or(U32.shln(lo, 4n), U32.and(rights, 15)),
            U32.or(U32.shln(hi, 4n), U32.shrn(lo, 28n)), U32.or(U32.shln(top, 4n), U32.shrn(hi, 28n))}

def without_rights(k: Key) -> Key:
  match k:
    case Words{lo, +hi, +top}:
      Words{U32.or(U32.shrn(lo, 4n), U32.shln(hi, 28n)), U32.or(U32.shrn(hi, 4n), U32.shln(top, 28n)), U32.shrn(top, 4n)}

# The turn and king squares take the low 13 bits. The remaining 48 bits
# hold officer groups, with the word boundary 19 bits into their encoding.
def board(kings: U32, +officers: Nat) -> Key:
  Words{U32.or(kings, U32.shln(U32.from_nat(officers), 13n)), U32.from_nat(Nat.div(officers, U32.to_nat(524288))), 0}

def officers(k: Key) -> Nat:
  match k:
    case Words{lo, hi, _}:
      Nat.add(U32.to_nat(U32.shrn(lo, 13n)), Nat.mul(U32.to_nat(U32.and(hi, 536870911)), U32.to_nat(524288)))
