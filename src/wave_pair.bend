import Base
import ./wave_rows.bend as Rows
import ../laws/laws.bend as L
import ./capture_tables.bend as Lower
import ./three_man_layers.bend as Single
import ./four_man_material.bend as M
import ./wave_index.bend as W
import ./wave_geometry.bend as G
import ./wave_map.bend as Path
import ./wave_view.bend as V
import ./wave_seed.bend as S
import ./wave_solve.bend as Solve

def prefix(t: U32) -> U32:
  match t:
    case 1: 33554432
    case 2: 16777216
    case 3: 50331648
    case _: 0

def layout(p: M.Pairing) -> W.Layout:
  match p:
    case M.Together{x,y}: W.Layout{M.number(x),M.number(y),True{},True{},64,64,13n}
    case M.Apart{x,y}: W.Layout{M.number(x),M.number(y),True{},False{},64,64,13n}

def frame(+w: Nat, p: M.Pairing) -> V.Layout:
  V.Layout{w,Path.Officers{p,w}}

def single(t: U32, a: U32, b: U32, x: U32, owner: Bool, turn: Bool) -> U32:
  +c = U32.or(G.choose(owner,262144,0),G.choose(turn,524288,0))
  U32.or(prefix(t),U32.or(c,U32.or(a,U32.or(U32.shln(b,6n),U32.shln(x,12n)))))

def result(v: L.WDL) -> U32:
  match v:
    case L.Loss{}: 3
    case L.Draw{}: 2
    case L.Win{}: 1

def captured(v: Maybe<&2,Single.Entry>) -> U32:
  match v:
    case None{}: 2
    case Some{Single.Row{_,x}}: result(x)

def rate(stock: Lower.Cache, r: S.Reset) -> U32:
  match r:
    case S.Capture{t,a,b,x,owner,turn}: captured(Lower.find(stock,single(t,a,b,x,owner,turn)))
    case _: 2

def ordinary(p: M.Pairing, stock: Lower.Cache) -> Array<U32>:
  Rows.fill(4096n,Solve.generate(~Lower.Cache,~rate,stock,layout(p)))
