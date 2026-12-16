import Base
import ./wave_map.bend as Path
import ./wave_page.bend as B
import ./fixed_board.bend as Fixed
import ./profile_table.bend as Match
import ../laws/laws.bend as L
import ./sparse_moves.bend as S
import ./array_image.bend as A
import ./pending_edges.bend as J
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P
import ./wave_view.bend as V
import ./wave_seal.bend as Seal
import ./wave_reply.bend as H

# A certified probe either agrees with the full solver or reports
# that the child isn't available. The latter fails this whole check.
def Probe(-X: Data) -> Type: @+c:X -> @+p:J.Reset -> H.Answer

def Read(-X: Data) -> Type: @+c:X -> @+p:J.Reset -> L.WDL

def Sound(~X: Data, ~probe: Probe(X), ~read: Read(X)) -> Type:
  @+c:X -> @+p:J.Reset -> H.Good(probe(c,p),read(c,p))

def known(a: H.Answer) -> Bool:
  match a:
    case Some{_}: True{}
    case None{}: False{}

def score(a: H.Answer) -> L.WDL:
  match a:
    case Some{v}: v
    case None{}: L.Draw{}

def ready(~X: Data, ~probe: Probe(X), +cache: X, xs: J.Pending) -> Bool:
  match xs:
    case D.End{}: True{}
    case D.Fixed{p,t}: known(probe(cache,p)) && ready(~X,~probe,cache,t)
    case D.Indexed{_,t}: ready(~X,~probe,cache,t)
    case D.TwoKeys{_,_,t}: ready(~X,~probe,cache,t)
    case D.ThreeKeys{_,_,_,t}: ready(~X,~probe,cache,t)
    case D.FourKeys{_,_,_,_,t}: ready(~X,~probe,cache,t)
    case _: False{}

# Resolve captures in the same tail call loop as the quiet addresses.
# No intermediate list of resolved edges is needed.
def scan(~pull: V.Reader(), ~X: Data, ~probe: Probe(X), +cache: X, +w: V.Layout, xs: J.Pending, ok: Bool, expected: P.Profile, state: V.State) -> Seal.Test:
  match xs ok:
    case _ False{}: V.compare(False{},expected,state)
    case D.End{} True{}: V.compare(True{},expected,state)
    case D.Fixed{p,t} True{}:
      +v = probe(cache,p)
      scan(~pull,~X,~probe,cache,w,t,known(v),expected,V.fixed(P.reset(score(v)),state))
    case D.Indexed{a, t} True{}: scan(~pull,~X,~probe,cache,w,t,True{}, expected, V.add(~pull,w, a, state))
    case D.TwoKeys{a, b, t} True{}: scan(~pull,~X,~probe,cache,w,t,True{}, expected, V.add(~pull,w, b, V.add(~pull,w, a, state)))
    case D.ThreeKeys{a, b, c, t} True{}: scan(~pull,~X,~probe,cache,w,t,True{}, expected, V.add(~pull,w, c, V.add(~pull,w, b, V.add(~pull,w, a, state))))
    case D.FourKeys{a, b, c, d, t} True{}: scan(~pull,~X,~probe,cache,w,t,True{}, expected, V.add(~pull,w, d, V.add(~pull,w, c, V.add(~pull,w, b, V.add(~pull,w, a, state)))))
    case _ True{}: V.compare(False{}, expected, state)

def adjusted(+a: H.Answer, +v: L.WDL, +rest: Bool, +all: Q.Ranks, +xs: D.Edges, +p: P.Profile, +expected: P.Profile, good: H.Good(a,v)) ->
    {known(a) && (rest && Q.accept(all,xs,P.better(p,P.reset(score(a))),expected)) ==
     (known(a) && rest) && Q.accept(all,xs,P.better(p,P.reset(v)),expected) : Bool}:
  match a:
    case None{}: {==}
    case Some{+x}: Equal.cong(L.WDL,Bool,y => rest && Q.accept(all,xs,P.better(p,P.reset(y)),expected),x,v,good)

def declined(+m: A.Snapshot, +expected: P.Profile, +p: P.Profile, -state: V.State, eq: {state == (A.restore(m),p) : V.State}) ->
    {V.compare(False{},expected,state) == (A.restore(m),False{}) : Seal.Test}:
  Equal.cong(V.State,Seal.Test,v => V.compare(False{},expected,v),state,(A.restore(m),p),eq)

def scanned(~pull: V.Reader(), ~plan: V.Plan(), ~exact: V.Reads(~pull,~plan),
    ~X: Data, ~probe: Probe(X), ~read: Read(X), ~good: Sound(~X,~probe,~read), +cache: X,
    +w: V.Layout, +xs: J.Pending, +ok: Bool, +m: A.Snapshot, +expected: P.Profile, +p: P.Profile,
    -state: V.State, eq: {state == (A.restore(m),p) : V.State}) ->
    {scan(~pull,~X,~probe,cache,w,xs,ok,expected,state) ==
     (A.restore(m),ok && (ready(~X,~probe,cache,xs) && Q.accept(V.all(plan(w),m),J.finish(~X,~read,cache,xs),p,expected))) : Seal.Test}:
  match xs ok:
    case _ False{}: declined(m,expected,p,state,eq)
    case D.End{} True{}: Equal.cong(V.State,Seal.Test,v => V.compare(True{},expected,v),state,(A.restore(m),p),eq)
    case D.Fixed{+q,+t} True{}:
      +a = probe(cache,q)
      +r = P.reset(score(a))
      %adjusted(a,read(cache,q),ready(~X,~probe,cache,t),V.all(plan(w),m),J.finish(~X,~read,cache,t),p,expected,good(cache,q)) :
        {scan(~pull,~X,~probe,cache,w,D.Fixed{q,t},True{},expected,state) == (A.restore(m),_) : Seal.Test}
      scanned(~pull,~plan,~exact,~X,~probe,~read,~good,cache,w,t,known(a),m,expected,P.better(p,r),V.fixed(r,state),
        Equal.cong(V.State,V.State,x => V.fixed(r,x),state,(A.restore(m),p),eq))
    case D.Indexed{+a, +t} True{}:
      -v1 = V.add(~pull,w, a, state)
      +p1 = Q.add(V.all(plan(w), m), a, p)
      e1 = V.added(~pull,~plan,~exact,w, a, m, p, state, eq)
      scanned(~pull,~plan,~exact,~X,~probe,~read,~good,cache,w,t,True{}, m, expected, p1, v1, e1)
    case D.TwoKeys{+a, +b, +t} True{}:
      -v1 = V.add(~pull,w, a, state)
      +p1 = Q.add(V.all(plan(w), m), a, p)
      e1 = V.added(~pull,~plan,~exact,w, a, m, p, state, eq)
      -v2 = V.add(~pull,w, b, v1)
      +p2 = Q.add(V.all(plan(w), m), b, p1)
      e2 = V.added(~pull,~plan,~exact,w, b, m, p1, v1, e1)
      scanned(~pull,~plan,~exact,~X,~probe,~read,~good,cache,w,t,True{}, m, expected, p2, v2, e2)
    case D.ThreeKeys{+a, +b, +c, +t} True{}:
      -v1 = V.add(~pull,w, a, state)
      +p1 = Q.add(V.all(plan(w), m), a, p)
      e1 = V.added(~pull,~plan,~exact,w, a, m, p, state, eq)
      -v2 = V.add(~pull,w, b, v1)
      +p2 = Q.add(V.all(plan(w), m), b, p1)
      e2 = V.added(~pull,~plan,~exact,w, b, m, p1, v1, e1)
      -v3 = V.add(~pull,w, c, v2)
      +p3 = Q.add(V.all(plan(w), m), c, p2)
      e3 = V.added(~pull,~plan,~exact,w, c, m, p2, v2, e2)
      scanned(~pull,~plan,~exact,~X,~probe,~read,~good,cache,w,t,True{}, m, expected, p3, v3, e3)
    case D.FourKeys{+a, +b, +c, +d, +t} True{}:
      -v1 = V.add(~pull,w, a, state)
      +p1 = Q.add(V.all(plan(w), m), a, p)
      e1 = V.added(~pull,~plan,~exact,w, a, m, p, state, eq)
      -v2 = V.add(~pull,w, b, v1)
      +p2 = Q.add(V.all(plan(w), m), b, p1)
      e2 = V.added(~pull,~plan,~exact,w, b, m, p1, v1, e1)
      -v3 = V.add(~pull,w, c, v2)
      +p3 = Q.add(V.all(plan(w), m), c, p2)
      e3 = V.added(~pull,~plan,~exact,w, c, m, p2, v2, e2)
      -v4 = V.add(~pull,w, d, v3)
      +p4 = Q.add(V.all(plan(w), m), d, p3)
      e4 = V.added(~pull,~plan,~exact,w, d, m, p3, v3, e3)
      scanned(~pull,~plan,~exact,~X,~probe,~read,~good,cache,w,t,True{}, m, expected, p4, v4, e4)
    case D.Wide{_, _} True{}: declined(m,expected,p,state,eq)
    case D.Other{_, _, _} True{}: declined(m,expected,p,state,eq)

def terminal(check: Bool, expected: P.Profile) -> Bool:
  match check:
    case False{}: Match.equal(expected,P.Drawn{})
    case True{}: Match.equal(expected,P.LossIn{0n})

def outcome(+check: Bool, +all: Q.Ranks, +expected: P.Profile) ->
    {terminal(check,expected) == Q.check(all,G.Vertex{False{},check,D.End{}},Q.Rank{expected}) : Bool}:
  match check:
    case False{}: {==}
    case True{}: {==}

def choose(~pull: V.Reader(), ~X: Data, ~probe: Probe(X), on: Bool, cache: X, w: V.Layout, xs: J.Pending, expected: P.Profile, a: Array<U32>) -> Seal.Test:
  match on:
    case False{}: scan(~V.read,~X,~probe,cache,w,xs,True{},expected,(a,P.LossIn{0n}))
    case True{}: scan(~pull,~X,~probe,cache,w,xs,True{},expected,(a,P.LossIn{0n}))

def chosen(~pull: V.Reader(), ~plan: V.Plan(), ~exact: V.Reads(~pull,~plan),
    ~X: Data, ~probe: Probe(X), ~read: Read(X), ~good: Sound(~X,~probe,~read), +on: Bool, +cache: X, +w: V.Layout, +xs: J.Pending,
    +m: A.Snapshot, +expected: P.Profile, yes: V.Fits(on,plan(w),w)) ->
    {choose(~pull,~X,~probe,on,cache,w,xs,expected,A.restore(m)) ==
     (A.restore(m),ready(~X,~probe,cache,xs) && Q.accept(V.all(w,m),J.finish(~X,~read,cache,xs),P.LossIn{0n},expected)) : Seal.Test}:
  match on:
    case False{}:
      scanned(~V.read,~(+u => u),~(+u => +j => +image => {==}),~X,~probe,~read,~good,cache,w,xs,True{},m,expected,P.LossIn{0n},(A.restore(m),P.LossIn{0n}),{==})
    case True{}:
      %yes : {choose(~pull,~X,~probe,on,cache,w,xs,expected,A.restore(m)) ==
       (A.restore(m),ready(~X,~probe,cache,xs) && Q.accept(V.all(_,m),J.finish(~X,~read,cache,xs),P.LossIn{0n},expected)) : Seal.Test}
      scanned(~pull,~plan,~exact,~X,~probe,~read,~good,cache,w,xs,True{},m,expected,P.LossIn{0n},(A.restore(m),P.LossIn{0n}),{==})

def begin(~X: Data, ~probe: Probe(X), cache: X, w: V.Layout, xs: J.Pending, expected: P.Profile, a: Array<U32>) -> Seal.Test:
  match w:
    case V.Layout{+n,Path.Pawns{B.Mobile{}}}:
      choose(~V.pawn(~B.Mobile{},~19n),~X,~probe,Nat.is_eq(19n,n),cache,w,xs,expected,a)
    case V.Layout{+n,Path.Pawns{B.Kings{}}}:
      choose(~V.pawn(~B.Kings{},~13n),~X,~probe,Nat.is_eq(13n,n),cache,w,xs,expected,a)
    case V.Layout{+n,Path.Officers{+pair,+v}}:
      choose(~V.officers,~X,~probe,Nat.is_eq(25n,n) && Nat.is_eq(25n,v),cache,w,xs,expected,a)
    case _: scan(~V.read,~X,~probe,cache,w,xs,True{},expected,(a,P.LossIn{0n}))

def began(~X: Data, ~probe: Probe(X), ~read: Read(X), ~good: Sound(~X,~probe,~read), +cache: X, +w: V.Layout, +xs: J.Pending, +m: A.Snapshot, +expected: P.Profile) ->
    {begin(~X,~probe,cache,w,xs,expected,A.restore(m)) ==
     (A.restore(m),ready(~X,~probe,cache,xs) && Q.accept(V.all(w,m),J.finish(~X,~read,cache,xs),P.LossIn{0n},expected)) : Seal.Test}:
  match w:
    case V.Layout{+n,Path.Pawns{B.Mobile{}}}:
      chosen(~V.pawn(~B.Mobile{},~19n),~V.slice(~B.Mobile{},~19n),~V.sliced(~B.Mobile{},~19n),~X,~probe,~read,~good,
        Nat.is_eq(19n,n),cache,w,xs,m,expected,V.fit(Nat.is_eq(19n,n),Path.Pawns{B.Mobile{}},19n,n,{==}))
    case V.Layout{+n,Path.Pawns{B.Kings{}}}:
      chosen(~V.pawn(~B.Kings{},~13n),~V.slice(~B.Kings{},~13n),~V.sliced(~B.Kings{},~13n),~X,~probe,~read,~good,
        Nat.is_eq(13n,n),cache,w,xs,m,expected,V.fit(Nat.is_eq(13n,n),Path.Pawns{B.Kings{}},13n,n,{==}))
    case V.Layout{+n,Path.Officers{+pair,+v}}:
      chosen(~V.officers,~V.pair,~V.paired,~X,~probe,~read,~good,
        Nat.is_eq(25n,n) && Nat.is_eq(25n,v),cache,w,xs,m,expected,V.shared(Nat.is_eq(25n,n) && Nat.is_eq(25n,v),pair,n,v,{==}))
    case V.Layout{_,Path.Pawns{B.Pair{}}}:
      scanned(~V.read,~(+u => u),~(+u => +j => +image => {==}),~X,~probe,~read,~good,cache,w,xs,True{},m,expected,P.LossIn{0n},(A.restore(m),P.LossIn{0n}),{==})
    case V.Layout{_,Path.RookPawn{_}}:
      scanned(~V.read,~(+u => u),~(+u => +j => +image => {==}),~X,~probe,~read,~good,cache,w,xs,True{},m,expected,P.LossIn{0n},(A.restore(m),P.LossIn{0n}),{==})

def follow(~X: Data, ~probe: Probe(X), cache: X, w: V.Layout, p: S.Position, xs: J.Pending, expected: P.Profile, a: Array<U32>) -> Seal.Test:
  match xs:
    case D.End{}: (a,terminal(S.checked(p),expected))
    case _: begin(~X,~probe,cache,w,xs,expected,a)

def final(~X: Data, ~read: Read(X), cache: X, p: S.Position, +xs: J.Pending) -> G.Graph:
  +empty = J.empty(xs)
  G.Vertex{Bool.not(empty),S.mate(empty,p),J.finish(~X,~read,cache,xs)}

def followed(~X: Data, ~probe: Probe(X), ~read: Read(X), ~good: Sound(~X,~probe,~read), +cache: X,
    +w: V.Layout, +p: S.Position, +xs: J.Pending, +expected: P.Profile, +m: A.Snapshot) ->
    {follow(~X,~probe,cache,w,p,xs,expected,A.restore(m)) ==
     (A.restore(m),ready(~X,~probe,cache,xs) && Q.check(V.all(w,m),final(~X,~read,cache,p,xs),Q.Rank{expected})) : Seal.Test}:
  match xs:
    case D.End{}: Equal.cong(Bool,Seal.Test,b => (A.restore(m),b),terminal(S.checked(p),expected),
      Q.check(V.all(w,m),G.Vertex{False{},S.checked(p),D.End{}},Q.Rank{expected}),outcome(S.checked(p),V.all(w,m),expected))
    case D.Fixed{_,_}: began(~X,~probe,~read,~good,cache,w,xs,m,expected)
    case D.Indexed{_,_}: began(~X,~probe,~read,~good,cache,w,xs,m,expected)
    case D.TwoKeys{_,_,_}: began(~X,~probe,~read,~good,cache,w,xs,m,expected)
    case D.ThreeKeys{_,_,_,_}: began(~X,~probe,~read,~good,cache,w,xs,m,expected)
    case D.FourKeys{_,_,_,_,_}: began(~X,~probe,~read,~good,cache,w,xs,m,expected)
    case D.Wide{_,_}: began(~X,~probe,~read,~good,cache,w,xs,m,expected)
    case D.Other{_,_,_}: began(~X,~probe,~read,~good,cache,w,xs,m,expected)

def can(~X: Data, ~probe: Probe(X), c: X, hint: H.Hint, xs: J.Pending) -> Bool:
  match hint:
    case None{}: False{}
    case Some{True{}}: True{}
    case Some{False{}}: ready(~X,~probe,c,xs)

def win(p: P.Profile) -> Bool: Match.equal(p,P.WinIn{0n})

def outside(+p: P.Profile, +all: Q.Ranks) ->
    {V.drawn(p) == Q.check(all,G.Outside{},Q.Rank{p}) : Bool}:
  match p:
    case P.Drawn{}: {==}
    case P.WinIn{_}: {==}
    case P.LossIn{_}: {==}

# Delay building a sparse list until a candidate capture needs it or the
# absence of moves calls for a checkmate test.
def fixed(~X: Data, ~probe: Probe(X), cache: X, w: V.Layout, q: Fixed.Target, xs: J.Pending, expected: P.Profile, a: Array<U32>) -> Seal.Test:
  match xs:
    case D.End{}: (a,terminal(S.checked(S.sparse(q)),expected))
    case _: begin(~X,~probe,cache,w,xs,expected,a)

def fixed_exact(~X: Data, ~probe: Probe(X), +cache: X, +w: V.Layout, +q: Fixed.Target, +xs: J.Pending, +expected: P.Profile, +m: A.Snapshot) ->
    {fixed(~X,~probe,cache,w,q,xs,expected,A.restore(m)) == follow(~X,~probe,cache,w,S.sparse(q),xs,expected,A.restore(m)) : Seal.Test}:
  match xs:
    case D.End{}: {==}
    case D.Fixed{_,_}: {==}
    case D.Indexed{_,_}: {==}
    case D.TwoKeys{_,_,_}: {==}
    case D.ThreeKeys{_,_,_,_}: {==}
    case D.FourKeys{_,_,_,_,_}: {==}
    case D.Wide{_,_}: {==}
    case D.Other{_,_,_}: {==}
