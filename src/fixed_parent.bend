import Base
import ./fixed_move.bend as H
import ../laws/move_rules.bend as C
import ./fixed_board.bend as F
import ./sparse_board.bend as B
import ./fixed_safety.bend as Fixed
import ./ray_masks.bend as M
import ./empty_target.bend as EmptyTarget

# Visit the source squares and query the destination without first
# materializing the sparse list of pieces.
def occupied(t: F.Four) -> M.Occupancy: Fixed.run(~Unit,~M.Occupancy,~M.place,Unit{},t,M.none())

def occupancy(+t: F.Four) -> {occupied(t) == M.occupied(F.as4(t)) : M.Occupancy}:
  Fixed.ran(~Unit,~M.Occupancy,~M.place,Unit{},t,M.none())

def get0(t: Nat, i: Nat) -> C.Cell: C.Vacant{}

def seek(~T: Data, ~next: T -> Nat -> C.Cell, t: F.Slot<T>, before: Bool, off: Nat) -> C.Cell:
  match t before off:
    case F.Empty{_} _ _: C.Vacant{}
    case F.Held{_, _, _, _} True{} _: C.Vacant{}
    case F.Held{_, w, k, _} False{} 0n: C.Man{w,k}
    case F.Held{_, _, _, r} False{} 1n+j: next(r,j)

def get(~T: Data, ~next: T -> Nat -> C.Cell, +t: F.Slot<T>, +i: Nat) -> C.Cell:
  +d = F.gap(~T,t)
  seek(~T,~next,t,Nat.is_lt(i,d),Nat.sub(i,d))

def sought(~T: Data, ~tail: T -> B.Board, ~next: T -> Nat -> C.Cell, +t: F.Slot<T>, +before: Bool, +off: Nat,
    rec: @+r:T -> @+j:Nat -> {next(r,j) == B.get(tail(r),j) : C.Cell}) ->
    {seek(~T,~next,t,before,off) == B.seek(F.node(~T,~tail,t),before,off) : C.Cell}:
  match t before off:
    case F.Empty{_} _ _: {==}
    case F.Held{_, _, _, _} True{} _: {==}
    case F.Held{_, _, _, _} False{} 0n: {==}
    case F.Held{_, _, _, +r} False{} 1n++j: rec(r,j)

def got(~T: Data, ~tail: T -> B.Board, ~next: T -> Nat -> C.Cell, +t: F.Slot<T>, +i: Nat,
    rec: @+r:T -> @+j:Nat -> {next(r,j) == B.get(tail(r),j) : C.Cell}) ->
    {get(~T,~next,t,i) == B.get(F.node(~T,~tail,t),i) : C.Cell}:
  +d = F.gap(~T,t)
  %F.same_gap(~T,~tail,t) : {get(~T,~next,t,i) == B.seek(F.node(~T,~tail,t),Nat.is_lt(i,_),Nat.sub(i,_)) : C.Cell}
  sought(~T,~tail,~next,t,Nat.is_lt(i,d),Nat.sub(i,d),rec)

def get1(t: F.Slot<Nat>, i: Nat) -> C.Cell: get(~Nat,~get0,t,i)
def get2(t: F.Slot<F.Slot<Nat>>, i: Nat) -> C.Cell: get(~F.Slot<Nat>,~get1,t,i)
def get3(t: F.Three, i: Nat) -> C.Cell: get(~F.Slot<F.Slot<Nat>>,~get2,t,i)

def read(clear: Bool, t: F.Four, b: U32) -> C.Cell:
  match clear:
    case True{}: C.Vacant{}
    case False{}: get(~F.Three,~get3,t,U32.to_nat(b))

def read_exact(+clear: Bool, +t: F.Four, +b: U32) ->
    {read(clear,t,b) == EmptyTarget.choose(clear,F.as4(t),b) : C.Cell}:
  match clear:
    case True{}: {==}
    case False{}:
      got(~F.Three,~F.as3,~get3,t,U32.to_nat(b),+r => +j =>
        got(~F.Slot<F.Slot<Nat>>,~F.as2,~get2,r,j,+q => +l =>
          got(~F.Slot<Nat>,~F.as1,~get1,q,l,+x => +i =>
            got(~Nat,~F.as0,~get0,x,i,+y => +m => {==}))))

# Clearing a source leaves three slots. The operation is the same as
# fixed_move.remove3 on the corresponding sparse board.
def pad(~T: Data, t: F.Slot<T>, d: Nat) -> F.Slot<T>:
  match t:
    case F.Empty{n}: F.Empty{Nat.add(d,n)}
    case F.Held{n,w,k,r}: F.Held{Nat.add(d,n),w,k,r}

def copied(~T: Data, ~tail: T -> B.Board, ~copy: B.Board -> Nat -> Maybe<&2,T>,
    +t: F.Slot<T>, +d: Nat, rec: @+r:T -> {Some{r} == copy(tail(r),0n) : Maybe<&2,T>}) ->
    {Some{pad(~T,t,d)} == H.fit(~T,~copy,F.node(~T,~tail,t),d) : Maybe<&2,F.Slot<T>>}:
  match t:
    case F.Empty{_}: {==}
    case F.Held{+n,+w,+k,+r}:
      Equal.cong(Maybe<&2,T>,Maybe<&2,F.Slot<T>>,H.front(~T,Nat.add(d,n),w,k),Some{r},copy(tail(r),0n),rec(r))

def unpadded(~T: Data, +r: F.Slot<T>, +m: Maybe<&2,F.Slot<T>>,
    eq: {Some{pad(~T,r,0n)} == m : Maybe<&2,F.Slot<T>>}) -> {Some{r} == m : Maybe<&2,F.Slot<T>>}:
  match r:
    case F.Empty{_}: eq
    case F.Held{_,_,_,_}: eq

def copied1(+t: F.Slot<Nat>, +d: Nat) -> {Some{pad(~Nat,t,d)} == H.fit1(F.as1(t),d) : Maybe<&2,F.Slot<Nat>>}:
  copied(~Nat,~F.as0,~H.fit0,t,d,+r => {==})

def copied2(+t: F.Slot<F.Slot<Nat>>, +d: Nat) -> {Some{pad(~F.Slot<Nat>,t,d)} == H.fit2(F.as2(t),d) : Maybe<&2,F.Slot<F.Slot<Nat>>>}:
  copied(~F.Slot<Nat>,~F.as1,~H.fit1,t,d,+r => unpadded(~Nat,r,H.fit1(F.as1(r),0n),copied1(r,0n)))

def copied3(+t: F.Three, +d: Nat) -> {Some{pad(~F.Slot<F.Slot<Nat>>,t,d)} == H.fit3(F.as3(t),d) : Maybe<&2,F.Three>}:
  copied(~F.Slot<F.Slot<Nat>>,~F.as2,~H.fit2,t,d,+r => unpadded(~F.Slot<Nat>,r,H.fit2(F.as2(r),0n),copied2(r,0n)))

def last(t: F.Slot<Nat>, before: Bool, off: Nat) -> Maybe<&2,Nat>:
  match t before off:
    case F.Held{n,_,_,r} False{} 0n: Some{Nat.add(1n+n,r)}
    case _ _ _: None{}

def last_exact(+t: F.Slot<Nat>, +before: Bool, +off: Nat) ->
    {last(t,before,off) == H.last(F.as1(t),before,off) : Maybe<&2,Nat>}:
  match t before off:
    case F.Empty{_} _ _: {==}
    case F.Held{_,_,_,_} True{} _: {==}
    case F.Held{_,_,_,_} False{} 0n: {==}
    case F.Held{_,_,_,_} False{} 1n+_: {==}

def remove0(+t: F.Slot<Nat>, +i: Nat) -> Maybe<&2,Nat>:
  +d = F.gap(~Nat,t)
  last(t,Nat.is_lt(i,d),Nat.sub(i,d))

def removed0(+t: F.Slot<Nat>, +i: Nat) -> {remove0(t,i) == H.remove0(F.as1(t),i) : Maybe<&2,Nat>}:
  +d = F.gap(~Nat,t)
  %F.same_gap(~Nat,~F.as0,t) : {remove0(t,i) == H.last(F.as1(t),Nat.is_lt(i,_),Nat.sub(i,_)) : Maybe<&2,Nat>}
  last_exact(t,Nat.is_lt(i,d),Nat.sub(i,d))

def change(~T: Data, ~next: @+r:F.Slot<T> -> @+i:Nat -> Maybe<&2,T>, t: F.Slot<F.Slot<T>>, before: Bool, off: Nat) ->
    Maybe<&2,F.Slot<T>>:
  match t before off:
    case F.Held{n,_,_,r} False{} 0n: Some{pad(~T,r,1n+n)}
    case F.Held{n,w,k,r} False{} 1n+j: H.front(~T,n,w,k,next(r,j))
    case _ _ _: None{}

def remove(~T: Data, ~next: @+r:F.Slot<T> -> @+i:Nat -> Maybe<&2,T>, +t: F.Slot<F.Slot<T>>, +i: Nat) ->
    Maybe<&2,F.Slot<T>>:
  +d = F.gap(~F.Slot<T>,t)
  change(~T,~next,t,Nat.is_lt(i,d),Nat.sub(i,d))

def changed(~T: Data, ~next: @+r:F.Slot<T> -> @+i:Nat -> Maybe<&2,T>, ~tail: F.Slot<T> -> B.Board,
    ~copy: B.Board -> Nat -> Maybe<&2,F.Slot<T>>, ~more: @+t:B.Board -> @+i:Nat -> Maybe<&2,T>,
    +t: F.Slot<F.Slot<T>>, +before: Bool, +off: Nat,
    all: @+r:F.Slot<T> -> @+d:Nat -> {Some{pad(~T,r,d)} == copy(tail(r),d) : Maybe<&2,F.Slot<T>>},
    rec: @+r:F.Slot<T> -> @+i:Nat -> {next(r,i) == more(tail(r),i) : Maybe<&2,T>}) ->
    {change(~T,~next,t,before,off) == H.remove(~T,~copy,~more,F.node(~F.Slot<T>,~tail,t),before,off) : Maybe<&2,F.Slot<T>>}:
  match t before off:
    case F.Empty{_} _ _: {==}
    case F.Held{_,_,_,_} True{} _: {==}
    case F.Held{+n,_,_,+r} False{} 0n: all(r,1n+n)
    case F.Held{+n,+w,+k,+r} False{} 1n++j:
      Equal.cong(Maybe<&2,T>,Maybe<&2,F.Slot<T>>,H.front(~T,n,w,k),next(r,j),more(tail(r),j),rec(r,j))

def removed(~T: Data, ~next: @+r:F.Slot<T> -> @+i:Nat -> Maybe<&2,T>, ~tail: F.Slot<T> -> B.Board,
    ~copy: B.Board -> Nat -> Maybe<&2,F.Slot<T>>, ~more: @+t:B.Board -> @+i:Nat -> Maybe<&2,T>,
    +t: F.Slot<F.Slot<T>>, +i: Nat,
    all: @+r:F.Slot<T> -> @+d:Nat -> {Some{pad(~T,r,d)} == copy(tail(r),d) : Maybe<&2,F.Slot<T>>},
    rec: @+r:F.Slot<T> -> @+i:Nat -> {next(r,i) == more(tail(r),i) : Maybe<&2,T>}) ->
    {remove(~T,~next,t,i) == H.remove(~T,~copy,~more,F.node(~F.Slot<T>,~tail,t),
      Nat.is_lt(i,B.gap(F.node(~F.Slot<T>,~tail,t))),Nat.sub(i,B.gap(F.node(~F.Slot<T>,~tail,t)))) : Maybe<&2,F.Slot<T>>}:
  +d = F.gap(~F.Slot<T>,t)
  %F.same_gap(~F.Slot<T>,~tail,t) : {remove(~T,~next,t,i) == H.remove(~T,~copy,~more,F.node(~F.Slot<T>,~tail,t),
    Nat.is_lt(i,_),Nat.sub(i,_)) : Maybe<&2,F.Slot<T>>}
  changed(~T,~next,~tail,~copy,~more,t,Nat.is_lt(i,d),Nat.sub(i,d),all,rec)

def remove1(+t: F.Slot<F.Slot<Nat>>, +i: Nat) -> Maybe<&2,F.Slot<Nat>>: remove(~Nat,~remove0,t,i)
def remove2(+t: F.Three, +i: Nat) -> Maybe<&2,F.Slot<F.Slot<Nat>>>: remove(~F.Slot<Nat>,~remove1,t,i)
def remove3(+t: F.Four, +i: Nat) -> Maybe<&2,F.Three>: remove(~F.Slot<F.Slot<Nat>>,~remove2,t,i)

def removed1(+t: F.Slot<F.Slot<Nat>>, +i: Nat) -> {remove1(t,i) == H.remove1(F.as2(t),i) : Maybe<&2,F.Slot<Nat>>}:
  removed(~Nat,~remove0,~F.as1,~H.fit1,~H.remove0,t,i,copied1,removed0)

def removed2(+t: F.Three, +i: Nat) -> {remove2(t,i) == H.remove2(F.as3(t),i) : Maybe<&2,F.Slot<F.Slot<Nat>>>}:
  removed(~F.Slot<Nat>,~remove1,~F.as2,~H.fit2,~H.remove1,t,i,copied2,removed1)

def removed3(+t: F.Four, +i: Nat) -> {remove3(t,i) == H.remove3(F.as4(t),i) : Maybe<&2,F.Three>}:
  removed(~F.Slot<F.Slot<Nat>>,~remove2,~F.as3,~H.fit3,~H.remove2,t,i,copied3,removed2)

def clear(m: Maybe<&2,F.Three>, t: F.Four, a: U32) -> H.Cleared:
  match m:
    case Some{s}: H.Slots{s}
    case None{}: H.Full{B.put(F.as4(t),a,C.Vacant{})}

def cleared(+m: Maybe<&2,F.Three>, +t: F.Four, +a: U32) -> {clear(m,t,a) == H.clear(m,F.as4(t),a) : H.Cleared}:
  match m:
    case Some{_}: {==}
    case None{}: {==}

def lift(+t: F.Four, +a: U32) -> H.Cleared:
  clear(remove3(t,U32.to_nat(a)),t,a)

def lifted(+t: F.Four, +a: U32) -> {lift(t,a) == H.lift(F.as4(t),a) : H.Cleared}:
  %removed3(t,U32.to_nat(a)) : {lift(t,a) == H.clear(_,F.as4(t),a) : H.Cleared}
  cleared(remove3(t,U32.to_nat(a)),t,a)
