import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./mapped_board.bend as B
import ./mapped_placement.bend as X
import ./board_symmetry.bend as S
import ./symmetric_moves.bend as M
import ./symmetric_value.bend as Value
import ./three_man_index.bend as I
import ./three_man_value.bend as V
import ./wave_single_index.bend as Slot
import ./wave_map.bend as Map
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# Without castling, put the owner's king in the same octant used
# for officer pairs. Check positions with rights in their own frame.
def white(k: U32) -> U32: U32.and(k,63)
def black(k: U32) -> U32: U32.and(U32.shrn(k,6n),63)
def extra(k: U32) -> U32: U32.and(U32.shrn(k,12n),63)
def owner(k: U32) -> Bool: I.bit(k,262144)
def turn(k: U32) -> Bool: I.bit(k,524288)

def direct(+k: U32) -> Bool:
  Slot.turn(k) || (owner(k) && Map.triangle(white(k),black(k)))

def transform(+a: U32, b: U32) -> U32:
  +mask = Map.reflection(a)
  U32.or(U32.or(U32.and(mask,1),U32.and(U32.shrn(mask,2n),2)),C.choose(Map.swap_axes(a,b,mask),4,0))

def orientation(+r: Bool, +k: U32) -> U32:
  transform(C.choose(r,black(k),white(k)),C.choose(r,white(k),black(k)))

def proposal(+f: U32, +r: Bool, +k: U32) -> U32:
  +a = S.square(f,C.choose(r,black(k),white(k)))
  +b = S.square(f,C.choose(r,white(k),black(k)))
  +x = S.square(f,extra(k))
  +color = C.choose(B.color(r,turn(k)),786432,262144)
  U32.or(U32.or(a,U32.shln(b,6n)),U32.or(U32.shln(x,12n),color))

def target(n: Nat, p: U32, raw: U32) -> U32: Slot.key(False{},U32.or(p,Slot.clip(n,raw)))

def man(+k: U32) -> C.Cell: C.Man{owner(k),I.decode(I.piece_code(k))}

def kings(+k: U32) -> C.Board:
  C.put(C.put(X.blank(),white(k),X.king(True{})),black(k),X.king(False{}))

def board(+k: U32) -> C.Board: C.put(kings(k),extra(k),man(k))

def royal(+f: U32, +r: Bool, +k: U32, +j: U32) -> Bool:
  X.compare(r,f,r,white(k),black(k),white(j),black(j),X.king(True{}),X.king(False{}),X.king(True{}),X.king(False{}))

def officer(+f: U32, +r: Bool, +k: U32, +j: U32) -> Bool:
  X.aligned(f,r,extra(k),extra(j),man(k),man(j))

def flags(+r: Bool, +k: U32, +j: U32) -> Bool:
  (U32.is_eq(I.rights(k),0) && U32.is_eq(I.rights(j),0)) && S.same(B.color(r,turn(k)),turn(j))

def aligned(+f: U32, +r: Bool, +k: U32, +j: U32) -> Bool:
  (U32.is_lt(f,8) && flags(r,k,j)) && (royal(f,r,k,j) && officer(f,r,k,j))

def matched(+f: U32, +g: U32, +r: Bool, +k: U32, +j: U32, +ok: S.Good(f,g),
    +eq: {royal(f,r,k,j) && officer(f,r,k,j) == True{} : Bool}) -> B.Match(f,r,board(k),board(j)):
  +l = royal(f,r,k,j)
  +u = officer(f,r,k,j)
  +pair = X.compared(r,f,g,r,X.blank(),X.blank(),white(k),black(k),white(j),black(j),
    X.king(True{}),X.king(False{}),X.king(True{}),X.king(False{}),ok,X.empty(f,r),K.and_left(l,u,eq))
  X.put(f,g,r,kings(k),kings(j),extra(k),extra(j),man(k),man(j),ok,pair,K.and_right(l,u,eq))

def decode(+k: U32, +h: Nat, no: {I.rights(k) == 0 : U32}) ->
    {I.position(k,h) == M.position(board(k),turn(k),h,64) : C.Position}:
  match k:
    case U32{_}:
      %Equal.sym(U32,I.rights(k),0,no) :
        {C.Pos{board(k),turn(k),_,64,h} == M.position(board(k),turn(k),h,64) : C.Position}
      {==}

def geometry(+n: Nat) -> Bool: Nat.is_eq(n,64n) && S.checked(n)

def Geometry() -> Data: Sigma<&2,&2,Nat,n => {geometry(n) == True{} : Bool}>

def equal(+n: Nat, +h: Nat, +f: U32, +r: Bool, +k: U32, +j: U32, geo: Geometry(), +yes: {aligned(f,r,k,j) == True{} : Bool}) ->
    {V.at_depth(n,I.position(k,h)) == V.at_depth(n,I.position(j,h)) : L.WDL}:
  (+d,+cert) = geo
  +width = Nat.is_eq(d,64n)
  +valid = S.checked(d)
  +eq = I.clocks_agree(d,64n,K.and_left(width,valid,cert))
  +a = U32.is_lt(f,8)
  +b = flags(r,k,j)
  +c = royal(f,r,k,j) && officer(f,r,k,j)
  +head = K.and_left(a && b,c,yes)
  +ok = S.certified(d,eq,f,K.and_left(a,b,head),K.and_right(width,valid,cert))
  +boards = matched(f,S.inverse(f),r,k,j,ok,K.and_right(a && b,c,yes))
  +check = K.and_right(a,b,head)
  +p = U32.is_eq(I.rights(k),0)
  +q = U32.is_eq(I.rights(j),0)
  +z = S.same(B.color(r,turn(k)),turn(j))
  +zero = K.and_left(p && q,z,check)
  +side = S.agree(B.color(r,turn(k)),turn(j),K.and_right(p && q,z,check))
  +left = decode(k,h,Move.eq_u32(I.rights(k),0,K.and_left(p,q,zero)))
  +right = decode(j,h,Move.eq_u32(I.rights(j),0,K.and_right(p,q,zero)))
  %Equal.sym(C.Position,I.position(k,h),M.position(board(k),turn(k),h,64),left) :
    {V.at_depth(n,_) == V.at_depth(n,I.position(j,h)) : L.WDL}
  %Equal.sym(C.Position,I.position(j,h),M.position(board(j),turn(j),h,64),right) :
    {V.at_depth(n,M.position(board(k),turn(k),h,64)) == V.at_depth(n,_) : L.WDL}
  %side : {V.at_depth(n,M.position(board(k),turn(k),h,64)) == V.at_depth(n,M.position(board(j),_,h,64)) : L.WDL}
  Value.three(n,f,S.inverse(f),r,board(k),board(j),turn(k),h,64,ok,boards)
