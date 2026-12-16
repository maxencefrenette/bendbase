import Base
import ../laws/move_rules.bend as C
import ./quiet_move.bend as Q
import ./sparse_moves.bend as P
import ./move_targets.bend as Targets
import ./pending_edges.bend as J
import ./four_man_graph.bend as D

# Changing the way quiet edges are recognized leaves the entire ordered
# list of links unchanged. Only legal generated rows need the proof.
def folded(~X: Data, ~Y: Data, ~fast: X -> P.Row -> J.Pending -> J.Pending, ~step: Y -> P.Row -> J.Pending -> J.Pending,
    ~base: X -> Y, ~board: X -> C.Board, ~each: @+x:X -> @+r:P.Row -> @+t:J.Pending -> Q.Rule(board(x), P.result(r)) ->
      {fast(x, r, t) == step(base(x), r, t) : J.Pending},
    +x: X, +xs: P.Rows, all: Q.All(board(x), P.dense(xs))) ->
    {P.fold(~X, ~J.Pending, ~fast, x, xs, D.End{}) == P.fold(~Y, ~J.Pending, ~step, base(x), xs, D.End{}) : J.Pending}:
  match xs:
    case Nil{}: {==}
    case +r <> +tail:
      (rule, more) = all
      +before = P.fold(~X, ~J.Pending, ~fast, x, tail, D.End{})
      +after = P.fold(~Y, ~J.Pending, ~step, base(x), tail, D.End{})
      %Equal.sym(J.Pending, before, after, folded(~X, ~Y, ~fast, ~step, ~base, ~board, ~each, x, tail, more)) :
        {fast(x, r, _) == step(base(x), r, after) : J.Pending}
      each(x, r, after, rule)

def from_board(+p: P.Position, +t: C.Board, eq: {C.board(P.expand(p)) == t : C.Board}) ->
    Q.All(t, P.dense(P.rows(p))):
  %eq : Q.All(_, P.dense(P.rows(p)))
  Q.rows(p)

def loaded(~X: Data, ~Y: Data, ~fast: X -> P.Row -> J.Pending -> J.Pending,
    ~land: P.Land(X,J.Pending), ~agrees: P.Agrees(~X,~J.Pending,~fast,~land), ~step: Y -> P.Row -> J.Pending -> J.Pending,
    ~base: X -> Y, ~board: X -> C.Board, ~each: @+x:X -> @+r:P.Row -> @+t:J.Pending -> Q.Rule(board(x), P.result(r)) ->
      {fast(x, r, t) == step(base(x), r, t) : J.Pending},
    +x: X, +book: Targets.Table, +p: P.Position, valid: Targets.Good(64n, book), eq: {C.board(P.expand(p)) == board(x) : C.Board}) ->
    {P.load(~X, ~J.Pending, ~fast, ~land, x, book, p, D.End{}) == P.fold(~Y, ~J.Pending, ~step, base(x), P.rows(p), D.End{}) : J.Pending}:
  +a = P.load(~X, ~J.Pending, ~fast, ~land, x, book, p, D.End{})
  +b = P.fold(~Y, ~J.Pending, ~step, base(x), P.rows(p), D.End{})
  +first = P.fold(~X, ~J.Pending, ~fast, x, P.rows(p), D.End{})
  %Equal.sym(J.Pending, a, first, P.loaded(~X, ~J.Pending, ~fast, ~land, ~agrees, x, book, p, D.End{}, valid)) : {_ == b : J.Pending}
  folded(~X, ~Y, ~fast, ~step, ~base, ~board, ~each, x, P.rows(p), from_board(p, board(x), eq))
