import Base
import ../laws/material.bend as Material
import ./material_class.bend as M
import ../laws/move_rules.bend as Chess

# KvK has no position entries in its byte representation.
def Table() -> Data: List<&2, Word(8n)>

def generate() -> Table:
  []

type Answer is Data:
  Draw{}
  Outside{}

def covers(c: M.Class) -> Bool:
  match c:
    case M.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{0n, 0n, 0n, 0n, 0n}}: True{}
    case _: False{}

def answer(covered: Bool) -> Answer:
  match covered:
    case True{}: Draw{}
    case False{}: Outside{}

# Keeping validation as a parameter lets the membership proof reason about
# its Boolean result for any board. The raw probe supplies the chess rule.
def belongs(valid: @+board:Chess.Board -> Bool -> Bool, p: Chess.Position) -> Bool:
  match p:
    case Chess.Pos{+board, white, _, _, _}:
      covers(M.class_of(board)) && valid(board, white)

def probe(t: Table, p: Chess.Position) -> Answer:
  match t:
    case Nil{}: answer(belongs(Material.admissible, p))
    case _ <> _: Outside{}
