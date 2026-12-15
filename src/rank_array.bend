import Base
import ./retrograde.bend as R
import ./graph_profiles.bend as Q

def rank(read: Array<U32> & U32) -> Array<U32> & Q.Ranks:
  (b, +code) = read
  (b, Q.Rank{R.profile(code)})

# A depth-first walk passes the completed left sibling to the right
# subtree. This keeps the array linear without a closure at every fork.
def State() -> Type: Array<U32> & Maybe<&2, Q.Ranks>

def start(a: Array<U32>) -> State: (a, None{})

def left(done: Array<U32> & Q.Ranks) -> State:
  (a, t) = done
  (a, Some{t})

def joined(l: Maybe<&2, Q.Ranks>, right: Array<U32> & Q.Ranks) -> Array<U32> & Q.Ranks:
  match l:
    case None{}: right
    case Some{t}:
      (a, r) = right
      (a, Q.join(t, r))

def finish(frozen: Array<U32> & Q.Ranks) -> Q.Ranks:
  (_, ranks) = frozen
  ranks
