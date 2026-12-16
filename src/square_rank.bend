import Base
import ../laws/move_rules.bend as C

# The three lowest bits form the file. During division by eight the
# highest of these bits becomes the next quotient bit. This avoids
# normalizing a full division for every square in the finite proofs.
def first(n: Nat, v: Word(n)) -> Bool:
  match n v:
    case 0n WNil{}: False{}
    case 1n+_ WCon{b,_}: b

def second(n: Nat, v: Word(n)) -> Bool:
  match n v:
    case 0n WNil{}: False{}
    case 1n+i WCon{_,t}: first(i,t)

def third(n: Nat, v: Word(n)) -> Bool:
  match n v:
    case 0n WNil{}: False{}
    case 1n+i WCon{_,t}: second(i,t)

def low(a: Bool, b: Bool, c: Bool) -> U32:
  U32{WCon{a,WCon{b,WCon{c,Word.zero(29n)}}}}

def file(+n: Nat, +v: Word(n)) -> U32: low(first(n,v),second(n,v),third(n,v))

def high(n: Nat, v: Word(n)) -> Word(n):
  match n v:
    case 0n WNil{}: WNil{}
    case 1n++j WCon{_,+t}: WCon{third(j,t),high(j,t)}

def step(+n: Nat, +q: Word(n), +x: Bool, +a: Bool, +b: Bool, +c: Bool) ->
    {U32.divmod.go.rec(n,x,8,(q,low(a,b,c))) == (WCon{c,q},low(x,a,b)) : Word(1n+n) & U32}:
  match x a b c:
    case False{} False{} False{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} True{} False{}: {==}
    case False{} False{} True{} True{}: {==}
    case False{} True{} False{} False{}: {==}
    case False{} True{} False{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} False{} False{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{}: {==}
    case True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def divided(+n: Nat, +v: Word(n)) ->
    {U32.divmod.go(n,v,8) == (high(n,v),file(n,v)) : Word(n) & U32}:
  match n v:
    case 0n WNil{}: {==}
    case 1n++j WCon{+b,+t}:
      %Equal.sym(Word(j) & U32,U32.divmod.go(j,t,8),(high(j,t),file(j,t)),divided(j,t)) :
        {U32.divmod.go.rec(j,b,8,_) == (high(n,v),file(n,v)) : Word(n) & U32}
      step(j,high(j,t),b,first(j,t),second(j,t),third(j,t))

def rank(s: U32) -> U32:
  match s:
    case U32{v}: U32{high(32n,v)}

def exact(+s: U32) -> {C.rank(s) == rank(s) : U32}:
  match s:
    case U32{+v}: Equal.cong(Word(32n) & U32,U32,U32.div.fin,U32.divmod.go(32n,v,8),(high(32n,v),file(32n,v)),divided(32n,v))
