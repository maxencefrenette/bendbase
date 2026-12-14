import Base
import ./table_address.bend as A
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_index.bend as I
import ./four_man_convergence.bend as F
import ./four_man_queue.bend as Queue
import ./graph_profiles.bend as Q
import ./capture_tables.bend as Lower
import ./wdl_trie.bend as T
import ./packed_wdl.bend as Pack

def checked(ok: Bool, width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache, t: Q.Ranks) -> T.Table:
  match ok:
    case True{}: Q.project(100n, t)
    case False{}: F.generate(width, pair, owner, cache)

def checked_good(+ok: Bool, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
    eq: {Q.verify(width, A.one(), A.zero(), D.Layout{pair, owner, width}, cache, t, t) == ok : Bool}, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, checked(ok, width, pair, owner, cache, t)):
  match ok:
    case True{}: Q.valid(100n, 0n, width, pair, owner, cache, t, {==}, eq, good)
    case False{}: F.generated(width, pair, owner, cache, good)

def full(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache) -> T.Table:
  +t = Queue.proposal(width, pair, owner, cache)
  checked(Q.verify(width, A.one(), A.zero(), D.Layout{pair, owner, width}, cache, t, t), width, pair, owner, cache, t)

def full_good(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, full(width, pair, owner, cache)):
  +t = Queue.proposal(width, pair, owner, cache)
  checked_good(Q.verify(width, A.one(), A.zero(), D.Layout{pair, owner, width}, cache, t, t), width, pair, owner, cache, t, {==}, good)

def build(complete: Bool, width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache) -> T.Table:
  match complete:
    case True{}: full(width, pair, owner, cache)
    case False{}: F.generate(width, pair, owner, cache)

def generate(+width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache) -> T.Table:
  Pack.compact(build(I.full_width(width), width, pair, owner, cache), width)

def built(+use: Bool, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, build(use, width, pair, owner, cache)):
  match use:
    case True{}: full_good(width, pair, owner, cache, good)
    case False{}: F.generated(width, pair, owner, cache, good)

def generated(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, generate(width, pair, owner, cache)):
  +s = {D.Layout{pair, owner, width} : D.Layout}
  +t = build(I.full_width(width), width, pair, owner, cache)
  Pack.valid(D.slot(s, 100n, 0n), t, width, A.one(), A.zero(), built(I.full_width(width), width, pair, owner, cache, good))

def accepts(+width: Nat, +pair: M.Pairing, +owner: Bool, cache: Lower.Cache, +t: Q.Ranks) -> Bool:
  Q.verify(width, A.one(), A.zero(), D.Layout{pair, owner, width}, cache, t, t)

def freeze(+width: Nat, t: Q.Ranks) -> T.Table: Pack.compact(Q.project(100n, t), width)

def accepted(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
    yes: {accepts(width, pair, owner, cache, t) == True{} : Bool}, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, freeze(width, t)):
  +s = {D.Layout{pair, owner, width} : D.Layout}
  Pack.valid(D.slot(s, 100n, 0n), Q.project(100n, t), width, A.one(), A.zero(),
    Q.valid(100n, 0n, width, pair, owner, cache, t, {==}, yes, good))
