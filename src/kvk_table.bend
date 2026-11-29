import Base
import ../laws/material.bend as Material
import ../laws/move_rules.bend as Chess

# KvK has no position entries in its byte representation.
def Table() -> Data: List<&2, Word(8n)>

def generate() -> Table:
  []

type Answer is Data:
  Draw{}
  Outside{}

def covers(c: Material.Class) -> Bool:
  match c:
    case Material.Versus{Material.Army{0n, 0n, 0n, 0n, 0n}, Material.Army{0n, 0n, 0n, 0n, 0n}}: True{}
    case _: False{}

def answer(covered: Bool) -> Answer:
  match covered:
    case True{}: Draw{}
    case False{}: Outside{}

# The table has no entries. A raw probe checks that the position belongs
# to its domain, then returns the same result for either side to move.
def probe(t: Table, p: Chess.Position) -> Answer:
  match t p:
    case Nil{} Chess.Pos{+board, white, _, _, _}:
      answer(covers(Material.class_of(board)) && Material.admissible(board, white))
    case _ <> _ _: Outside{}
