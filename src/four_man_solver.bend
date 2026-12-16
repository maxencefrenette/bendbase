import Base
import ./table_address.bend as A
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_convergence.bend as F
import ./capture_tables.bend as Lower
import ./wdl_trie.bend as T
import ./packed_wdl.bend as Pack

def slow(+width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache) -> T.Table:
  Pack.compact(F.generate(width, pair, owner, cache), width)

def slow_good(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, slow(width, pair, owner, cache)):
  +s = {D.Layout{pair, owner, width} : D.Layout}
  Pack.valid(D.slot(s, 100n, 0n), F.generate(width, pair, owner, cache), width, A.one(), A.zero(), F.generated(width, pair, owner, cache, good))
