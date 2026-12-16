import Base
import ./single_symmetry.bend as Sym
import ./kvk_move.bend as Move
import ./wdl_trie.bend as Trie
import ../laws/laws.bend as L
import ./array_image.bend as A
import ./wave_page.bend as B
import ./wave_seal.bend as Seal
import ./wave_single_index.bend as I
import ./wave_single_audit.bend as Audit
import ./three_man_layers.bend as T
import ./three_man_index.bend as Index
import ./three_man_value.bend as V
import ./clock_profile.bend as P
import ./profile_table.bend as Q
import ./move_targets.bend as Moves
import ./table_address.bend as Key
import ./king_safety.bend as K

def test(v: U32, +r: Audit.Verdict) -> Bool:
  Audit.pass(r) && Q.equal(B.profile(v),Audit.score(r))

# Every reused label has a directly checked representative. Comparing the
# entire distance label makes the same reuse valid at every clock depth.
def reuse(+f: U32, +r: Bool, +k: U32, +j: U32, v: U32, +w: U32) -> Bool:
  ((I.available(False{},j) && U32.is_ne(w,0)) && Sym.direct(j)) &&
    (U32.is_eq(v,w) && Sym.aligned(f,r,k,j))

def inspect(direct: Bool, +n: Nat, +p: U32, +k: U32, book: Moves.Table, v: U32, m: A.Snapshot) -> Bool:
  match direct:
    case True{}: test(v,Audit.result(n,p,T.position(book,k),m))
    case False{}:
      +r = Bool.not(Sym.owner(k))
      +f = Sym.orientation(r,k)
      +j = Sym.target(n,p,Sym.proposal(f,r,k))
      reuse(f,r,k,j,v,Seal.raw(B.Mobile{},m,I.slot(j)))

def verify(on: Bool, n: Nat, p: U32, +k: U32, book: Moves.Table, v: U32, m: A.Snapshot) -> Bool:
  match on:
    case False{}: True{}
    case True{}: inspect(Sym.direct(k),n,p,k,book,v,m)

def verify_slot(active: Bool, n: Nat, p: U32, +k: U32, book: Moves.Table, +m: A.Snapshot) -> Bool:
  match active:
    case False{}: True{}
    case True{}:
      +v = Seal.raw(B.Mobile{},m,I.slot(k))
      +on = U32.is_ne(v,0)
      Seal.present(on,T.used(k)) && verify(on,n,p,k,book,v,m)

def check(n: Nat, p: U32, book: Moves.Table, m: A.Snapshot, +castle: Bool, +k: U32) -> Bool:
  verify_slot(I.available(castle,k),n,p,k,book,m)

def checked(d: Nat, +bit: Key.Key, +i: Key.Key, +n: Nat, +p: U32, +book: Moves.Table, +m: A.Snapshot) -> Bool:
  match d:
    case 0n:
      +k = U32.or(p,Key.low(i))
      check(n,p,book,m,False{},I.key(False{},k)) && check(n,p,book,m,True{},I.key(True{},k))
    case 1n++j:
      +next = Key.double(bit)
      checked(j,next,i,n,p,book,m) && checked(j,next,Key.combine(i,bit),n,p,book,m)

def Equation(+n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot) -> Data:
  {test(Seal.raw(B.Mobile{},m,I.slot(k)), Audit.result(n,p,T.position(Moves.table(d),k),m)) == True{} : Bool}

def Prev(f: Nat, +h: Nat, n: Nat, p: U32, m: A.Snapshot) -> Data:
  match f:
    case 0n: {Nat.is_lt(h,100n) == False{} : Bool}
    case 1n++j: Sigma<&2,&2,{Nat.is_lt(h,100n) == True{} : Bool},_ => T.Valid(j,1n+h,T.Compact{n,p,I.Layer{j,m}})>

def step(+j: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot,
    +prior: Prev(1n+j,h,n,p,m), +ok: Equation(n,p,d,k,m)) ->
    T.RowCorrect(1n+j,h,T.Row{k,P.value(1n+j,Seal.value(B.Mobile{},m,I.slot(k)))}):
  (+below, previous) = prior
  +t = {T.Compact{n,p,I.Layer{j,m}} : T.Table}
  +node = T.position(Moves.table(d),k)
  +r = Audit.result(n,p,node,m)
  +v = Seal.value(B.Mobile{},m,I.slot(k))
  +x = Q.equal(v,Audit.score(r))
  +one = K.and_left(Audit.pass(r),x,ok)
  +two = K.and_right(Audit.pass(r),x,ok)
  %Equal.sym(P.Profile,v,Audit.score(r),Q.equal_sound(v,Audit.score(r),two)) :
    T.RowCorrect(1n+j,h,T.Row{k,P.value(1n+j,_)})
  %Audit.entry(j,h,n,p,m,node,k,below,{==},one) : T.RowCorrect(1n+j,h,_)
  T.used_correct(d,k,True{},j,h,t,previous)

def row(+f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot,
    +prior: Prev(f,h,n,p,m), ok: Equation(n,p,d,k,m)) ->
    T.RowCorrect(f,h,T.Row{k,P.value(f,Seal.value(B.Mobile{},m,I.slot(k)))}):
  match f:
    case 0n:
      +v = Seal.value(B.Mobile{},m,I.slot(k))
      Equal.trans(L.WDL,P.value(0n,v),L.Draw{},V.terminal(Index.position(k,h)),P.zero(v),T.horizon_correct(h,k,False{},prior))
    case 1n++j: step(j,h,n,p,d,k,m,prior,ok)

def Fits(+f: Nat, +m: A.Snapshot, v: I.View) -> Data:
  match v:
    case I.Layer{+j,+s}: Sigma<&2,&2,{j == f : Nat},_ => {s == m : A.Snapshot}>
    case I.Scores{t}: Sigma<&2,&2,{f == 100n : Nat},_ => Seal.Good(B.Mobile{},t,m)>

def same_active(+f: Nat, +m: A.Snapshot, +v: I.View, +k: U32, ok: Fits(f,m,v)) ->
    {I.present(v,k) == U32.is_ne(Seal.raw(B.Mobile{},m,I.slot(k)),0) : Bool}:
  match v:
    case I.Layer{_,+s}:
      (_,eq) = ok
      Equal.cong(A.Snapshot,Bool,x => U32.is_ne(Seal.raw(B.Mobile{},x,I.slot(k)),0),s,m,eq)
    case I.Scores{+t}:
      (_,yes) = ok
      Seal.active(B.Mobile{},t,m,I.slot(k),yes)

def same_value(+f: Nat, +m: A.Snapshot, +v: I.View, +k: U32, ok: Fits(f,m,v)) ->
    {I.value(v,k) == P.value(f,Seal.value(B.Mobile{},m,I.slot(k))) : L.WDL}:
  match v:
    case I.Layer{+j,+s}:
      (eq,ptr) = ok
      %eq : {I.value(v,k) == P.value(_,Seal.value(B.Mobile{},m,I.slot(k))) : L.WDL}
      Equal.cong(A.Snapshot,L.WDL,x => P.value(j,Seal.value(B.Mobile{},x,I.slot(k))),s,m,ptr)
    case I.Scores{+t}:
      (eq,yes) = ok
      %Equal.sym(Nat,f,100n,eq) : {I.value(v,k) == P.value(_,Seal.value(B.Mobile{},m,I.slot(k))) : L.WDL}
      Seal.exact(B.Mobile{},t,m,I.slot(k),yes)


def Verified(+n: Nat, +p: U32, d: Nat, m: A.Snapshot) -> Data:
  {checked(n,Key.one(),Key.zero(),n,p,Moves.table(d),m) == True{} : Bool}

def following(+len: Nat, +bit: Key.Key, +i: Key.Key, +high: Bool, +n: Nat, +p: U32, +book: Moves.Table, +m: A.Snapshot,
    ok: {checked(1n+len,bit,i,n,p,book,m) == True{} : Bool}) ->
    {checked(len,Key.double(bit),Trie.next_prefix(high,bit,i),n,p,book,m) == True{} : Bool}:
  match high:
    case False{}:
      +z = Key.double(bit)
      K.and_left(checked(len,z,i,n,p,book,m),checked(len,z,Key.combine(i,bit),n,p,book,m),ok)
    case True{}:
      +z = Key.double(bit)
      K.and_right(checked(len,z,i,n,p,book,m),checked(len,z,Key.combine(i,bit),n,p,book,m),ok)

def reach(+len: Nat, +bit: Key.Key, +i: Key.Key, +key: Key.Key, +n: Nat, +p: U32, +book: Moves.Table, +m: A.Snapshot,
    ok: {checked(len,bit,i,n,p,book,m) == True{} : Bool}) ->
    {check(n,p,book,m,False{},I.key(False{},U32.or(p,Key.low(Trie.address(len,bit,i,key))))) == True{} : Bool}:
  match len:
    case 0n:
      +k = U32.or(p,Key.low(i))
      K.and_left(check(n,p,book,m,False{},I.key(False{},k)),check(n,p,book,m,True{},I.key(True{},k)),ok)
    case 1n++j:
      +high = Key.odd(key)
      reach(j,Key.double(bit),Trie.next_prefix(high,bit,i),Key.half(key),n,p,book,m,following(j,bit,i,high,n,p,book,m,ok))

def located(+n: Nat, +p: U32, +d: Nat, +m: A.Snapshot, +raw: U32, all: Verified(n,p,d,m)) ->
    {check(n,p,Moves.table(d),m,False{},Sym.target(n,p,raw)) == True{} : Bool}:
  %Equal.sym(U32,I.clip(n,raw),Key.low(Trie.address(n,Key.one(),Key.zero(),Key.small(raw))),I.clipped(n,raw)) :
    {check(n,p,Moves.table(d),m,False{},I.key(False{},U32.or(p,_))) == True{} : Bool}
  reach(n,Key.one(),Key.zero(),Key.small(raw),n,p,Moves.table(d),m,all)

def primary(+n: Nat, +p: U32, +d: Nat, +m: A.Snapshot, +k: U32,
    +yes: {(I.available(False{},k) && U32.is_ne(Seal.raw(B.Mobile{},m,I.slot(k)),0)) && Sym.direct(k) == True{} : Bool},
    ok: {check(n,p,Moves.table(d),m,False{},k) == True{} : Bool}) -> Equation(n,p,d,k,m):
  +active = I.available(False{},k)
  +v = Seal.raw(B.Mobile{},m,I.slot(k))
  +on = U32.is_ne(v,0)
  +direct = Sym.direct(k)
  +both = K.and_left(active && on,direct,yes)
  +book = Moves.table(d)
  +slot = Equal.cong(Bool,Bool,x => verify_slot(x,n,p,k,book,m),active,True{},K.and_left(active,on,both))
  +live = Equal.cong(Bool,Bool,x => verify(x,n,p,k,book,v,m),on,True{},K.and_right(active,on,both))
  +ready = Equal.cong(Bool,Bool,x => inspect(x,n,p,k,book,v,m),direct,True{},K.and_right(active && on,direct,yes))
  %ready : {_ == True{} : Bool}
  %live : {_ == True{} : Bool}
  K.and_right(Seal.present(on,T.used(k)),verify(on,n,p,k,book,v,m),
    Equal.trans(Bool,verify_slot(True{},n,p,k,book,m),verify_slot(active,n,p,k,book,m),True{},
      Equal.sym(Bool,verify_slot(active,n,p,k,book,m),verify_slot(True{},n,p,k,book,m),slot),ok))

def copied(+f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot, +g: U32, +r: Bool, +j: U32,
    geo: Sym.Geometry(), prior: Prev(f,h,n,p,m),
    target: {check(n,p,Moves.table(d),m,False{},j) == True{} : Bool},
    +ok: {reuse(g,r,k,j,Seal.raw(B.Mobile{},m,I.slot(k)),Seal.raw(B.Mobile{},m,I.slot(j))) == True{} : Bool}) ->
    T.RowCorrect(f,h,T.Row{k,P.value(f,Seal.value(B.Mobile{},m,I.slot(k)))}):
  +v = Seal.raw(B.Mobile{},m,I.slot(k))
  +w = Seal.raw(B.Mobile{},m,I.slot(j))
  +ready = (I.available(False{},j) && U32.is_ne(w,0)) && Sym.direct(j)
  +eq = U32.is_eq(v,w)
  +hit = Sym.aligned(g,r,k,j)
  +test = K.and_right(ready,eq && hit,ok)
  +direct = primary(n,p,d,m,j,K.and_left(ready,eq && hit,ok),target)
  +same = Sym.equal(f,h,g,r,k,j,geo,K.and_right(eq,hit,test))
  %Equal.sym(U32,v,w,Move.eq_u32(v,w,K.and_left(eq,hit,test))) :
    {P.value(f,B.profile(_)) == V.at_depth(f,Index.position(k,h)) : L.WDL}
  %Equal.sym(L.WDL,V.at_depth(f,Index.position(k,h)),V.at_depth(f,Index.position(j,h)),same) :
    {P.value(f,B.profile(w)) == _ : L.WDL}
  row(f,h,n,p,d,j,m,prior,direct)

def inspected(+direct: Bool, +f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot,
    geo: Sym.Geometry(), all: Verified(n,p,d,m), prior: Prev(f,h,n,p,m),
    ok: {inspect(direct,n,p,k,Moves.table(d),Seal.raw(B.Mobile{},m,I.slot(k)),m) == True{} : Bool}) ->
    T.RowCorrect(f,h,T.Row{k,P.value(f,Seal.value(B.Mobile{},m,I.slot(k)))}):
  match direct:
    case True{}: row(f,h,n,p,d,k,m,prior,ok)
    case False{}:
      +r = Bool.not(Sym.owner(k))
      +g = Sym.orientation(r,k)
      +raw = Sym.proposal(g,r,k)
      copied(f,h,n,p,d,k,m,g,r,Sym.target(n,p,raw),geo,prior,located(n,p,d,m,raw,all),ok)

def found(+f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot, +v: I.View, +on: Bool,
    +geo: Sym.Geometry(), +all: Verified(n,p,d,m), prior: Prev(f,h,n,p,m), fit: Fits(f,m,v), ok: {verify(on,n,p,k,Moves.table(d),Seal.raw(B.Mobile{},m,I.slot(k)),m) == True{} : Bool}) ->
    T.Found(f,h,T.packed_entry(on,k,v)):
  match on:
    case False{}: Unit{}
    case True{}:
      %Equal.sym(L.WDL,I.value(v,k),P.value(f,Seal.value(B.Mobile{},m,I.slot(k))),same_value(f,m,v,k,fit)) :
        T.RowCorrect(f,h,T.Row{k,_})
      inspected(Sym.direct(k),f,h,n,p,d,k,m,geo,all,prior,ok)

def claimed(+f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot, +v: I.View, +active: Bool,
    +geo: Sym.Geometry(), +all: Verified(n,p,d,m), prior: Prev(f,h,n,p,m), +fit: Fits(f,m,v), ok: {verify_slot(active,n,p,k,Moves.table(d),m) == True{} : Bool}) ->
    T.Found(f,h,T.packed_entry(active && I.present(v,k),k,v)):
  match active:
    case False{}: Unit{}
    case True{}:
      +b = Seal.raw(B.Mobile{},m,I.slot(k))
      +on = U32.is_ne(b,0)
      %Equal.sym(Bool,I.present(v,k),on,same_active(f,m,v,k,fit)) :
        T.Found(f,h,T.packed_entry(_,k,v))
      found(f,h,n,p,d,k,m,v,on,geo,all,prior,fit,K.and_right(Seal.present(on,T.used(k)),verify(on,n,p,k,Moves.table(d),b,m),ok))

def claim(+f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +k: U32, +m: A.Snapshot, +v: I.View, +active: Bool,
    +geo: Sym.Geometry(), +all: Verified(n,p,d,m), prior: Prev(f,h,n,p,m), +fit: Fits(f,m,v), ok: {verify_slot(active,n,p,k,Moves.table(d),m) == True{} : Bool}) ->
    T.Found(f,h,T.unpack(v,active,k)):
  %Equal.sym(Maybe<&2,T.Entry>,T.unpack(v,active,k),T.packed_entry(active && I.present(v,k),k,v),T.unpacked(v,active,k)) :
    T.Found(f,h,_)
  claimed(f,h,n,p,d,k,m,v,active,geo,all,prior,fit,ok)

def grid(+f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +m: A.Snapshot, +v: I.View, +len: Nat, +bit: Key.Key, +i: Key.Key,
    +geo: Sym.Geometry(), +all: Verified(n,p,d,m), +prior: Prev(f,h,n,p,m), +fit: Fits(f,m,v), +ok: {checked(len,bit,i,n,p,Moves.table(d),m) == True{} : Bool}) ->
    T.Grid(f,h,len,bit,i,p,v):
  match len:
    case 0n:
      +k = U32.or(p,Key.low(i))
      +a = I.key(False{},k)
      +b = I.key(True{},k)
      +l = check(n,p,Moves.table(d),m,False{},a)
      +r = check(n,p,Moves.table(d),m,True{},b)
      (claim(f,h,n,p,d,a,m,v,I.available(False{},a),geo,all,prior,fit,K.and_left(l,r,ok)),
       claim(f,h,n,p,d,b,m,v,I.available(True{},b),geo,all,prior,fit,K.and_right(l,r,ok)))
    case 1n++j:
      +next = Key.double(bit)
      +right = Key.combine(i,bit)
      +l = checked(j,next,i,n,p,Moves.table(d),m)
      +r = checked(j,next,right,n,p,Moves.table(d),m)
      (grid(f,h,n,p,d,m,v,j,next,i,geo,all,prior,fit,K.and_left(l,r,ok)),
       grid(f,h,n,p,d,m,v,j,next,right,geo,all,prior,fit,K.and_right(l,r,ok)))

def prev(+geo: Sym.Geometry(), +f: Nat, +h: Nat, +n: Nat, +p: U32, +d: Nat, +m: A.Snapshot,
    +ok: Verified(n,p,d,m), +span: {T.horizon_fits(f,h) == True{} : Bool}) -> Prev(f,h,n,p,m):
  match f:
    case 0n: K.not_true(Nat.is_lt(h,100n),span)
    case 1n++j:
      +l = Nat.is_lt(h,100n)
      +r = T.horizon_fits(j,1n+h)
      (K.and_left(l,r,span),
       grid(j,1n+h,n,p,d,m,I.Layer{j,m},n,Key.one(),Key.zero(),geo,ok,prev(geo,j,1n+h,n,p,d,m,ok,K.and_right(l,r,span)),({==},{==}),ok))

def valid(+geo: Sym.Geometry(), +n: Nat, +p: U32, +d: Nat, +m: A.Snapshot, +t: B.Page, +ok: Verified(n,p,d,m),
    seal: Seal.Good(B.Mobile{},t,m), span: {T.horizon_fits(100n,0n) == True{} : Bool}) ->
    T.Valid(100n,0n,T.Compact{n,p,I.Scores{t}}):
  grid(100n,0n,n,p,d,m,I.Scores{t},n,Key.one(),Key.zero(),geo,ok,prev(geo,100n,0n,n,p,d,m,ok,span),({==},seal),ok)
