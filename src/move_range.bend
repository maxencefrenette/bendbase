import Base

# Comparisons to consecutive unsigned bounds. An input strictly below the
# upper bound is either below the lower bound or equal to it.
def adjacent(c: Cmp, d: Cmp) -> Bool:
  match c d:
    case LT{} LT{}: True{}
    case EQ{} LT{}: True{}
    case GT{} EQ{}: True{}
    case GT{} GT{}: True{}
    case _ _: False{}

def incrementable(n: Nat, x: Word(n)) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match x:
        case WCon{False{}, _}: True{}
        case WCon{True{}, t}: incrementable(p, t)

def even_step(+bit: Bool, +c: Cmp) ->
    {adjacent(Word.cmp.fin(bit, False{}, c), Word.cmp.fin(bit, True{}, c)) == True{} : Bool}:
  match bit c:
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def odd_step(+bit: Bool, +c: Cmp, +d: Cmp, next: {adjacent(c, d) == True{} : Bool}) ->
    {adjacent(Word.cmp.fin(bit, True{}, c), Word.cmp.fin(bit, False{}, d)) == True{} : Bool}:
  match bit c d:
    case False{} LT{} LT{}: {==}
    case False{} LT{} EQ{}: next
    case False{} LT{} GT{}: next
    case False{} EQ{} LT{}: {==}
    case False{} EQ{} EQ{}: next
    case False{} EQ{} GT{}: next
    case False{} GT{} LT{}: next
    case False{} GT{} EQ{}: {==}
    case False{} GT{} GT{}: {==}
    case True{} LT{} LT{}: {==}
    case True{} LT{} EQ{}: next
    case True{} LT{} GT{}: next
    case True{} EQ{} LT{}: {==}
    case True{} EQ{} EQ{}: next
    case True{} EQ{} GT{}: next
    case True{} GT{} LT{}: next
    case True{} GT{} EQ{}: {==}
    case True{} GT{} GT{}: {==}

def consecutive(+n: Nat, +x: Word(n), +lo: Word(n), ok: {incrementable(n, lo) == True{} : Bool}) ->
    {adjacent(Word.cmp(n, x, lo), Word.cmp(n, x, Word.inc(n, lo))) == True{} : Bool}:
  match n:
    case 0n: ok
    case 1n++p:
      match x lo:
        case WCon{+b, +t} WCon{False{}, +l}: even_step(b, Word.cmp(p, t, l))
        case WCon{+b, +t} WCon{True{}, +l}:
          odd_step(b, Word.cmp(p, t, l), Word.cmp(p, t, Word.inc(p, l)), consecutive(p, t, l, ok))

def can_inc(x: U32) -> Bool:
  match x:
    case U32{w}: incrementable(32n, w)

def step(+x: U32, +i: U32, ok: {can_inc(i) == True{} : Bool}) ->
    {adjacent(U32.cmp(x, i), U32.cmp(x, U32.inc(i))) == True{} : Bool}:
  match x i:
    case U32{+w} U32{+lo}: consecutive(32n, w, lo, ok)

def fits(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++i: can_inc(U32.from_nat(i)) && fits(i)

def zero_bit(+bit: Bool, +c: Cmp, nonneg: {Cmp.is_lt(c) == False{} : Bool}) ->
    {Cmp.is_lt(Word.cmp.fin(bit, False{}, c)) == False{} : Bool}:
  match bit c:
    case False{} LT{}: nonneg
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
    case True{} LT{}: nonneg
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def word_nonnegative(+n: Nat, +x: Word(n)) -> {Cmp.is_lt(Word.cmp(n, x, Word.zero(n))) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++p:
      match x:
        case WCon{+b, +t}: zero_bit(b, Word.cmp(p, t, Word.zero(p)), word_nonnegative(p, t))

def nonnegative(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  match x:
    case U32{+w}: word_nonnegative(32n, w)
