import Base
import ../laws/laws.bend as L
import ./pawn_layers.bend as P
import ./four_man_layers.bend as G
import ./table_layout.bend as I
import ./pawn_cache.bend as B
import ./table_address.bend as A
import ./wdl_trie.bend as T
import ./five_man_layers.bend as Stream

# An effective en-passant target needs just one sweep. Files are
# independent jobs, so stay on the same worker for this small plane.
def score(+prev: T.Table, g: G.Graph) -> T.Table:
  match g:
    case G.Outside{}: T.Uniform{L.Draw{}}
    case G.Vertex{on,mate,edges}: T.Uniform{P.node(0n,prev,on,mate,edges)}
    case G.Partition{l,r}: T.join(score(prev,l),score(prev,r))

def scored(+prev: T.Table, +g: G.Graph) -> {score(prev,g) == P.sweep(0n,prev,g) : T.Table}:
  match g:
    case G.Outside{}: {==}
    case G.Vertex{_,_,_}: {==}
    case G.Partition{+l,+r}:
      %scored(prev,l) : {score(prev,g) == T.join(_,P.sweep(0n,prev,r)) : T.Table}
      %scored(prev,r) : {score(prev,g) == T.join(score(prev,l),_) : T.Table}
      {==}

def walk(n: Nat, +bit: A.Key, +k: A.Key, +w: Nat, +s: I.Layout, +ep: U32, +c: B.Stock, +t: T.Table) -> T.Table:
  match n:
    case 0n: score(t,P.vertex(True{}, w,s,ep,c,k,P.enabled(s,k)))
    case 1n++j:
      +b = A.double(bit)
      T.join(walk(j,b,k,w,s,ep,c,t),walk(j,b,A.combine(k,bit),w,s,ep,c,t))

def walked(+n: Nat, +bit: A.Key, +k: A.Key, +w: Nat, +s: I.Layout, +ep: U32, +c: B.Stock, +t: T.Table) ->
    {walk(n,bit,k,w,s,ep,c,t) == Stream.sweep(n,bit,k,w,s,ep,c,0n,t) : T.Table}:
  match n:
    case 0n: scored(t,P.vertex(True{}, w,s,ep,c,k,P.enabled(s,k)))
    case 1n++j:
      +b = A.double(bit)
      +i = A.combine(k,bit)
      %walked(j,b,k,w,s,ep,c,t) : {walk(n,bit,k,w,s,ep,c,t) == T.join(_,Stream.sweep(j,b,i,w,s,ep,c,0n,t)) : T.Table}
      %walked(j,b,i,w,s,ep,c,t) : {walk(n,bit,k,w,s,ep,c,t) == T.join(walk(j,b,k,w,s,ep,c,t),_) : T.Table}
      {==}
