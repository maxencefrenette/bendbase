import Base
import ./officer_atlas.bend as Atlas
import ./profile_projection.bend as Project
import ./queue_image.bend as Image
import ./table_address.bend as A
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_index.bend as I
import ./four_man_convergence.bend as F
import ./four_man_queue.bend as Queue
import ./graph_profiles.bend as Q
import ./symmetric_profiles.bend as Sym
import ./mirror_profiles.bend as Mirror
import ./capture_tables.bend as Lower
import ./wdl_trie.bend as T
import ./packed_wdl.bend as Pack

def freeze(width: Nat, t: Q.Ranks) -> T.Table: Project.project(width, t)

def slow(+width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache) -> T.Table:
  Pack.compact(F.generate(width, pair, owner, cache), width)

def slow_good(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, slow(width, pair, owner, cache)):
  +s = {D.Layout{pair, owner, width} : D.Layout}
  Pack.valid(D.slot(s, 100n, 0n), F.generate(width, pair, owner, cache), width, A.one(), A.zero(), F.generated(width, pair, owner, cache, good))

def checked(ok: Bool, width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache, t: Q.Ranks) -> T.Table:
  match ok:
    case True{}: freeze(width, t)
    case False{}: slow(width, pair, owner, cache)

def checked_good(+ok: Bool, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
    eq: {Sym.accepts(Sym.squares(width), width, pair, owner, cache, t) == ok : Bool}, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, checked(ok, width, pair, owner, cache, t)):
  match ok:
    case True{}:
      +s = {D.Layout{pair, owner, width} : D.Layout}
      Project.valid(D.slot(s, 100n, 0n), width, A.one(), A.zero(), t, Sym.accepted(Sym.squares(width), width, pair, owner, cache, t, eq, good))
    case False{}: slow_good(width, pair, owner, cache, good)

def full(e: Bool, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache) -> T.Table:
  +g = Queue.graph(width, pair, owner, cache)
  +t = Queue.proposal(width, pair, owner, g)
  checked(Sym.certify(e, Sym.squares(width), width, pair, owner, cache, t, g), width, pair, owner, cache, t)

def full_good(+e: Bool, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache),
              owns: Atlas.Valid(e, owner), sure: Atlas.Valid(e, Atlas.group(False{}, I.ordered_pair(pair), width))) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, full(e, width, pair, owner, cache)):
  +g = Queue.graph(width, pair, owner, cache)
  +t = Queue.proposal(width, pair, owner, g)
  checked_good(Sym.certify(e, Sym.squares(width), width, pair, owner, cache, t, g), width, pair, owner, cache, t,
    Sym.certified(e, Sym.squares(width), width, pair, owner, cache, t, Image.proposed(width, pair, owner, g), owns, sure), good)

def build(e: Bool, complete: Bool, width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache) -> T.Table:
  match complete:
    case True{}: full(e, width, pair, owner, cache)
    case False{}: slow(width, pair, owner, cache)

def generate(+width: Nat, pair: M.Pairing, owner: Bool, cache: Lower.Cache) -> T.Table:
  build(False{}, I.full_width(width), width, pair, owner, cache)

def built(+e: Bool, +use: Bool, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache),
          owns: Atlas.Valid(e, owner), sure: Atlas.Valid(e, Atlas.group(False{}, I.ordered_pair(pair), width))) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, build(e, use, width, pair, owner, cache)):
  match use:
    case True{}: full_good(e, width, pair, owner, cache, good, owns, sure)
    case False{}: slow_good(width, pair, owner, cache, good)

def generated(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, generate(width, pair, owner, cache)):
  built(False{}, I.full_width(width), width, pair, owner, cache, good, Unit{}, Unit{})

def accepts(+width: Nat, +pair: M.Pairing, +owner: Bool, cache: Lower.Cache, +t: Q.Ranks) -> Bool:
  Sym.accepts(Sym.squares(width), width, pair, owner, cache, t)

def accepted(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
    yes: {accepts(width, pair, owner, cache, t) == True{} : Bool}, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, freeze(width, t)):
  +s = {D.Layout{pair, owner, width} : D.Layout}
  Project.valid(D.slot(s, 100n, 0n), width, A.one(), A.zero(), t,
    Sym.accepted(Sym.squares(width), width, pair, owner, cache, t, yes, good))

def reflected(e: Bool, +width: Nat, +pair: M.Pairing, cache: Lower.Cache, t: Q.Ranks) -> Bool:
  Mirror.run(e, width, pair, cache, t)

def reflection_good(+e: Bool, +width: Nat, +pair: M.Pairing, +cache: Lower.Cache, +t: Q.Ranks,
    first: {accepts(width, pair, True{}, cache, t) == True{} : Bool}, other: {reflected(e, width, pair, cache, t) == True{} : Bool},
    valid: Atlas.Valid(e, Atlas.group(True{}, I.ordered_pair(pair), width)),
    good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, False{}, width}, 100n, 0n, freeze(width, t)):
  +s = {D.Layout{pair, False{}, width} : D.Layout}
  Project.valid(D.slot(s, 100n, 0n), width, A.one(), A.zero(), t,
    Sym.accepted_reflection(Sym.squares(width), width, pair, cache, t, first, Mirror.exact(e, width, pair, cache, t, valid, other), good))
