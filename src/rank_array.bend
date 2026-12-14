import Base
import ./retrograde.bend as R
import ./graph_profiles.bend as Q

def rank(read: Array<U32> & U32) -> Array<U32> & Q.Ranks:
  (b, +code) = read
  (b, Q.Rank{R.decode(code, U32.is_ne(U32.and(code, 1), 0))})

def joined(l: Q.Ranks, right: Array<U32> & Q.Ranks) -> Array<U32> & Q.Ranks:
  (a, r) = right
  (a, Q.join(l, r))

def then_right(left: Array<U32> & Q.Ranks, rest: Array<U32> -> Q.Ranks -> Array<U32> & Q.Ranks) -> Array<U32> & Q.Ranks:
  (a, l) = left
  rest(a, l)

def finish(frozen: Array<U32> & Q.Ranks) -> Q.Ranks:
  (_, ranks) = frozen
  ranks
