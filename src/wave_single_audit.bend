import Base
import ./three_man_value.bend as V
import ../laws/laws.bend as L
import ./array_image.bend as A
import ./wave_page.bend as B
import ./wave_seal.bend as Seal
import ./wave_single_index.bend as I
import ./three_man_layers.bend as T
import ./three_man_edges.bend as D
import ./three_man_sparse.bend as Sparse
import ./clock_profile.bend as P
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# Fold the legal successors using the current array. The same equations
# also determine the few positions in which castling remains possible.
type Verdict is Data:
  Verdict{ok: Bool, profile: P.Profile}

def score(r: Verdict) -> P.Profile:
  Verdict{_, p} = r
  p

def pass(r: Verdict) -> Bool:
  Verdict{ok, _} = r
  ok

def quiet(+n: Nat, +p: U32, +k: U32, +v: U32) -> Verdict:
  +j = I.address(n,p,k)
  Verdict{(I.available(I.turn(k),j) && U32.is_ne(v,0)) && U32.is_eq(k,j), P.quiet(B.profile(v))}

def slot(n: Nat, p: U32, k: U32) -> U32: I.slot(I.address(n,p,k))

def checked(n: Nat, p: U32, k: U32, s: U32, x: Array<U32> & U32) -> Array<U32> & Verdict:
  (a, v) = x
  (a, quiet(n,p,k,B.place(v,B.lane(s))))

def read(n: Nat, p: U32, k: U32, +s: U32, a: Array<U32>) -> Array<U32> & Verdict:
  checked(n,p,k,s,a[B.location(B.Mobile{},s)])

def edge(+n: Nat, +p: U32, e: D.Edge, a: Array<U32>) -> Array<U32> & Verdict:
  match e:
    case D.Indexed{+k}: read(n,p,k,slot(n,p,k),a)
    case D.Fixed{v}: (a,Verdict{True{},P.reset(v)})
    case D.Other{_,_}: (a,Verdict{False{},P.Drawn{}})

def reference(+n: Nat, +p: U32, e: D.Edge, m: A.Snapshot) -> Verdict:
  match e:
    case D.Indexed{+k}: quiet(n,p,k,Seal.raw(B.Mobile{},m,slot(n,p,k)))
    case D.Fixed{v}: Verdict{True{},P.reset(v)}
    case D.Other{_,_}: Verdict{False{},P.Drawn{}}

def exact(+n: Nat, +p: U32, +e: D.Edge, +m: A.Snapshot) ->
    {edge(n,p,e,A.restore(m)) == (A.restore(m),reference(n,p,e,m)) : Array<U32> & Verdict}:
  match e:
    case D.Indexed{+k}:
      +s = slot(n,p,k)
      +i = B.location(B.Mobile{},s)
      Equal.cong(Array<U32> & U32, Array<U32> & Verdict, r => checked(n,p,k,s,r),
        Array.get(U32,A.restore(m),i),(A.restore(m),A.read(m,i)),A.exact(m,i))
    case D.Fixed{_}: {==}
    case D.Other{_,_}: {==}

def step(+a: Verdict, +b: Verdict) -> Verdict:
  Verdict{pass(a) && pass(b),P.better(score(a),score(b))}

def add(r: Verdict, v: Array<U32> & Verdict) -> Array<U32> & Verdict:
  (a, b) = v
  (a,step(r,b))

def walk(+n: Nat, +p: U32, xs: Sparse.Edges, v: Array<U32> & Verdict) -> Array<U32> & Verdict:
  match xs v:
    case Nil{} _: v
    case e <> t _:
      (a,r) = v
      walk(n,p,t,add(r,edge(n,p,e,a)))

def fold(+n: Nat, +p: U32, xs: Sparse.Edges, +m: A.Snapshot, r: Verdict) -> Verdict:
  match xs:
    case Nil{}: r
    case e <> t: fold(n,p,t,m,step(r,reference(n,p,e,m)))

def walked(+n: Nat, +p: U32, +xs: Sparse.Edges, +m: A.Snapshot, +r: Verdict) ->
    {walk(n,p,xs,(A.restore(m),r)) == (A.restore(m),fold(n,p,xs,m,r)) : Array<U32> & Verdict}:
  match xs:
    case Nil{}: {==}
    case +e <> +t:
      +v = reference(n,p,e,m)
      %Equal.sym(Array<U32> & Verdict, edge(n,p,e,A.restore(m)),(A.restore(m),v),exact(n,p,e,m)) :
        {walk(n,p,t,add(r,_)) == (A.restore(m),fold(n,p,xs,m,r)) : Array<U32> & Verdict}
      walked(n,p,t,m,step(r,v))

def initial() -> Verdict: Verdict{True{},P.LossIn{0n}}

def terminal(mate: Bool) -> Verdict:
  match mate:
    case True{}: initial()
    case False{}: Verdict{True{},P.Drawn{}}

def evaluate(n: Nat, p: U32, node: T.Node, a: Array<U32>) -> Array<U32> & Verdict:
  match node:
    case T.Position{_,False{},mate,_}: (a,terminal(mate))
    case T.Position{_,True{},_,xs}: walk(n,p,xs,(a,initial()))

def result(n: Nat, p: U32, node: T.Node, m: A.Snapshot) -> Verdict:
  match node:
    case T.Position{_,False{},mate,_}: terminal(mate)
    case T.Position{_,True{},_,xs}: fold(n,p,xs,m,initial())

def evaluated(+n: Nat, +p: U32, +node: T.Node, +m: A.Snapshot) ->
    {evaluate(n,p,node,A.restore(m)) == (A.restore(m),result(n,p,node,m)) : Array<U32> & Verdict}:
  match node:
    case T.Position{_,False{},_,_}: {==}
    case T.Position{_,True{},_,+xs}: walked(n,p,xs,m,initial())


def linked(+f: Nat, +h: Nat, +n: Nat, +p: U32, +m: A.Snapshot, +k: U32,
    +ok: {pass(reference(n,p,D.Indexed{k},m)) == True{} : Bool}) ->
    {L.flip(T.edge_value(f,h,T.Compact{n,p,I.Layer{f,m}},D.Indexed{k})) ==
      P.value(1n+f,score(reference(n,p,D.Indexed{k},m))) : L.WDL}:
  +j = I.address(n,p,k)
  +v = {I.Layer{f,m} : I.View}
  +on = I.available(I.turn(k),j) && I.present(v,j)
  +same = U32.is_eq(k,j)
  +y = Seal.value(B.Mobile{},m,I.slot(j))
  %Equal.sym(Bool,on,True{},K.and_left(on,same,ok)) :
    {L.flip(T.key_read(f,1n+h,k,T.packed_entry(_,j,v))) == P.value(1n+f,P.quiet(y)) : L.WDL}
  %Equal.sym(Bool,same,True{},K.and_right(on,same,ok)) :
    {L.flip(T.key_hit(f,1n+h,k,P.value(f,y),_)) == P.value(1n+f,P.quiet(y)) : L.WDL}
  Equal.sym(L.WDL,P.value(1n+f,P.quiet(y)),L.flip(P.value(f,y)),P.waited(f,y))

def flipped(+f: Nat, +h: Nat, +n: Nat, +p: U32, +m: A.Snapshot, +e: D.Edge, ok: {pass(reference(n,p,e,m)) == True{} : Bool}) ->
    {L.flip(T.edge_value(f,h,T.Compact{n,p,I.Layer{f,m}},e)) ==
      P.value(1n+f,score(reference(n,p,e,m))) : L.WDL}:
  match e:
    case D.Indexed{+k}: linked(f,h,n,p,m,k,ok)
    case D.Fixed{+v}: Equal.sym(L.WDL,P.value(1n+f,P.reset(v)),L.flip(v),P.reset_value(f,v))
    case D.Other{_,_}:
      Empty.absurd({L.flip(T.edge_value(f,h,T.Compact{n,p,I.Layer{f,m}},e)) == P.value(1n+f,P.Drawn{}) : L.WDL},Move.absurd_bool(ok))

def carries(+n: Nat, +p: U32, +xs: Sparse.Edges, +m: A.Snapshot, +r: Verdict, +ok: {pass(fold(n,p,xs,m,r)) == True{} : Bool}) ->
    {pass(r) == True{} : Bool}:
  match xs:
    case Nil{}: ok
    case +e <> +t:
      +q = reference(n,p,e,m)
      K.and_left(pass(r),pass(q),carries(n,p,t,m,step(r,q),ok))

def folded(+f: Nat, +h: Nat, +n: Nat, +p: U32, +m: A.Snapshot, +xs: Sparse.Edges, +r: Verdict,
    +ok: {pass(fold(n,p,xs,m,r)) == True{} : Bool}) ->
    {T.best_edges(f,h,T.Compact{n,p,I.Layer{f,m}},xs,P.value(1n+f,score(r))) ==
      P.value(1n+f,score(fold(n,p,xs,m,r))) : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +e <> +t:
      +q = reference(n,p,e,m)
      +s = step(r,q)
      +all = {T.Compact{n,p,I.Layer{f,m}} : T.Table}
      +a = P.value(1n+f,score(r))
      +x = L.flip(T.edge_value(f,h,all,e))
      +y = P.value(1n+f,score(q))
      hit = K.and_right(pass(r),pass(q),carries(n,p,t,m,s,ok))
      eq = Equal.trans(L.WDL,L.better(a,x),L.better(a,y),P.value(1n+f,score(s)),
        Equal.cong(L.WDL,L.WDL,u => L.better(a,u),x,y,flipped(f,h,n,p,m,e,hit)),P.best(1n+f,score(r),score(q)))
      %Equal.sym(L.WDL,L.better(a,x),P.value(1n+f,score(s)),eq) :
        {T.best_edges(f,h,all,t,_) == P.value(1n+f,score(fold(n,p,xs,m,r))) : L.WDL}
      folded(f,h,n,p,m,t,s,ok)

def key(node: T.Node) -> U32:
  T.Position{k,_,_,_} = node
  k

def entry(+f: Nat, +h: Nat, +n: Nat, +p: U32, +m: A.Snapshot, +node: T.Node, +k: U32,
    +below: {Nat.is_lt(h,100n) == True{} : Bool},
    eq: {key(node) == k : U32},
    +ok: {pass(result(n,p,node,m)) == True{} : Bool}) ->
    {T.evaluate(f,h,T.Compact{n,p,I.Layer{f,m}},node) == T.Row{k,P.value(1n+f,score(result(n,p,node,m)))} : T.Entry}:
  match node:
    case T.Position{+j,True{},_,+xs}:
      %eq : {T.evaluate(f,h,T.Compact{n,p,I.Layer{f,m}},node) == T.Row{_,P.value(1n+f,score(result(n,p,node,m)))} : T.Entry}
      Equal.cong(L.WDL,T.Entry,x => T.Row{j,x},T.best_edges(f,h,T.Compact{n,p,I.Layer{f,m}},xs,L.Loss{}),
        P.value(1n+f,score(fold(n,p,xs,m,initial()))),folded(f,h,n,p,m,xs,initial(),ok))
    case T.Position{+j,False{},True{},_}:
      %eq : {T.evaluate(f,h,T.Compact{n,p,I.Layer{f,m}},node) == T.Row{_,L.Loss{}} : T.Entry}
      %Equal.sym(Bool,Nat.is_lt(h,100n),True{},below) : {T.Row{j,V.terminal_value(_,True{})} == T.Row{j,L.Loss{}} : T.Entry}
      {==}
    case T.Position{+j,False{},False{},_}:
      %eq : {T.evaluate(f,h,T.Compact{n,p,I.Layer{f,m}},node) == T.Row{_,L.Draw{}} : T.Entry}
      %Equal.sym(Bool,Nat.is_lt(h,100n),True{},below) : {T.Row{j,V.terminal_value(_,False{})} == T.Row{j,L.Draw{}} : T.Entry}
      {==}
