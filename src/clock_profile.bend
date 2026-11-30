import Base
import ../laws/laws.bend as L

# A decisive result becomes visible once the remaining clock budget exceeds
# the number of quiet plies to reach it. Draws occupy the rest of the horizon.
type Profile is Data:
  WinIn{plies: Nat}
  LossIn{plies: Nat}
  Drawn{}

def after(r: Nat, n: Nat, +v: L.WDL) -> L.WDL:
  match r n:
    case 0n _: L.Draw{}
    case 1n+_ 0n: v
    case 1n+i 1n+j: after(i, j, v)

def value(r: Nat, p: Profile) -> L.WDL:
  match p:
    case WinIn{n}: after(r, n, L.Win{})
    case LossIn{n}: after(r, n, L.Loss{})
    case Drawn{}: L.Draw{}

def reset(v: L.WDL) -> Profile:
  match v:
    case L.Win{}: LossIn{0n}
    case L.Loss{}: WinIn{0n}
    case L.Draw{}: Drawn{}

def quiet(p: Profile) -> Profile:
  match p:
    case WinIn{n}: LossIn{1n+n}
    case LossIn{n}: WinIn{1n+n}
    case Drawn{}: Drawn{}

def better(a: Profile, b: Profile) -> Profile:
  match a b:
    case WinIn{x} WinIn{y}: WinIn{Nat.min(x, y)}
    case WinIn{x} _: WinIn{x}
    case _ WinIn{y}: WinIn{y}
    case LossIn{x} LossIn{y}: LossIn{Nat.max(x, y)}
    case _ _: Drawn{}

def zero(+p: Profile) -> {value(0n, p) == L.Draw{} : L.WDL}:
  match p:
    case WinIn{_}: {==}
    case LossIn{_}: {==}
    case Drawn{}: {==}

def flipped(+r: Nat, +n: Nat, +v: L.WDL) -> {after(r, n, L.flip(v)) == L.flip(after(r, n, v)) : L.WDL}:
  match r n:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n++i 1n++j: flipped(i, j, v)

def waited(+r: Nat, +p: Profile) -> {value(1n+r, quiet(p)) == L.flip(value(r, p)) : L.WDL}:
  match p:
    case WinIn{+n}: flipped(r, n, L.Win{})
    case LossIn{+n}: flipped(r, n, L.Loss{})
    case Drawn{}: {==}

def reset_value(+r: Nat, +v: L.WDL) -> {value(1n+r, reset(v)) == L.flip(v) : L.WDL}:
  match v:
    case L.Win{}: {==}
    case L.Loss{}: {==}
    case L.Draw{}: {==}

def win_left(+v: L.WDL) -> {L.better(L.Win{}, v) == L.Win{} : L.WDL}:
  match v:
    case L.Win{}: {==}
    case L.Loss{}: {==}
    case L.Draw{}: {==}

def win_right(+v: L.WDL) -> {L.better(v, L.Win{}) == L.Win{} : L.WDL}:
  match v:
    case L.Win{}: {==}
    case L.Loss{}: {==}
    case L.Draw{}: {==}

def loss_left(+v: L.WDL) -> {L.better(L.Loss{}, v) == v : L.WDL}:
  match v:
    case L.Win{}: {==}
    case L.Loss{}: {==}
    case L.Draw{}: {==}

def loss_right(+v: L.WDL) -> {L.better(v, L.Loss{}) == v : L.WDL}:
  match v:
    case L.Win{}: {==}
    case L.Loss{}: {==}
    case L.Draw{}: {==}

def min_win(+r: Nat, +a: Nat, +b: Nat) ->
    {L.better(after(r, a, L.Win{}), after(r, b, L.Win{})) == after(r, Nat.min(a, b), L.Win{}) : L.WDL}:
  match r a b:
    case 0n _ _: {==}
    case 1n++i 0n _: win_left(after(1n+i, b, L.Win{}))
    case 1n++i 1n++x 0n: win_right(after(i, x, L.Win{}))
    case 1n++i 1n++x 1n++y: min_win(i, x, y)

def max_loss(+r: Nat, +a: Nat, +b: Nat) ->
    {L.better(after(r, a, L.Loss{}), after(r, b, L.Loss{})) == after(r, Nat.max(a, b), L.Loss{}) : L.WDL}:
  match r a b:
    case 0n _ _: {==}
    case 1n++i 0n _: loss_left(after(1n+i, b, L.Loss{}))
    case 1n++i 1n++x 0n: loss_right(after(i, x, L.Loss{}))
    case 1n++i 1n++x 1n++y: max_loss(i, x, y)

def draw_win(+r: Nat, +a: Nat) -> {L.better(L.Draw{}, after(r, a, L.Win{})) == after(r, a, L.Win{}) : L.WDL}:
  match r a:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n++i 1n++x: draw_win(i, x)

def draw_loss(+r: Nat, +a: Nat) -> {L.better(L.Draw{}, after(r, a, L.Loss{})) == L.Draw{} : L.WDL}:
  match r a:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n++i 1n++x: draw_loss(i, x)

def mixed(+r: Nat, +a: Nat, +b: Nat) ->
    {L.better(after(r, a, L.Win{}), after(r, b, L.Loss{})) == after(r, a, L.Win{}) : L.WDL}:
  match r a b:
    case 0n _ _: {==}
    case 1n++i 0n _: win_left(after(1n+i, b, L.Loss{}))
    case 1n++i 1n++x 0n: loss_right(after(i, x, L.Win{}))
    case 1n++i 1n++x 1n++y: mixed(i, x, y)

def commute(+a: L.WDL, +b: L.WDL) -> {L.better(a, b) == L.better(b, a) : L.WDL}:
  match a b:
    case L.Win{} L.Win{}: {==}
    case L.Win{} L.Loss{}: {==}
    case L.Win{} L.Draw{}: {==}
    case L.Loss{} L.Win{}: {==}
    case L.Loss{} L.Loss{}: {==}
    case L.Loss{} L.Draw{}: {==}
    case L.Draw{} L.Win{}: {==}
    case L.Draw{} L.Loss{}: {==}
    case L.Draw{} L.Draw{}: {==}

def swap(+a: L.WDL, +b: L.WDL, +v: L.WDL, eq: {L.better(b, a) == v : L.WDL}) -> {L.better(a, b) == v : L.WDL}:
  Equal.trans(L.WDL, L.better(a, b), L.better(b, a), v, commute(a, b), eq)

def best(+r: Nat, +a: Profile, +b: Profile) ->
    {L.better(value(r, a), value(r, b)) == value(r, better(a, b)) : L.WDL}:
  match a b:
    case WinIn{+x} WinIn{+y}: min_win(r, x, y)
    case WinIn{+x} LossIn{+y}: mixed(r, x, y)
    case WinIn{+x} Drawn{}: swap(value(r, a), L.Draw{}, value(r, a), draw_win(r, x))
    case LossIn{+x} WinIn{+y}: swap(value(r, a), value(r, b), value(r, b), mixed(r, y, x))
    case LossIn{+x} LossIn{+y}: max_loss(r, x, y)
    case LossIn{+x} Drawn{}: swap(value(r, a), L.Draw{}, L.Draw{}, draw_loss(r, x))
    case Drawn{} WinIn{+y}: draw_win(r, y)
    case Drawn{} LossIn{+y}: draw_loss(r, y)
    case Drawn{} Drawn{}: {==}
