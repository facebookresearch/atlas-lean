/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 2-DIMENSIONAL BANDWIDTH is NP-complete

Source:
Z. Miller and J. B. Orlin, "NP-completeness for minimizing maximum edge length in grid
embeddings", Journal of Algorithms 6(1) (1985), 10-16, doi:10.1016/0196-6774(85)90016-1
(problem EDGE LENGTH);
S. N. Bhatt and S. S. Cosmadakis, "The complexity of minimizing wire lengths in VLSI
layouts", Information Processing Letters 25 (1987), 263-267,
doi:10.1016/0020-0190(87)90173-6 (the case `K = 1`, `G` a tree);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the one-dimensional
problem).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth

/-!
# 2-DIMENSIONAL BANDWIDTH is NP-complete

INSTANCE: a graph `G = (V, E)` and a nonnegative integer `K`.
QUESTION: is there a one-to-one map `f` of `V` into the points of the integer lattice `ℤ²` such
that `|x(f(u)) - x(f(v))| + |y(f(u)) - y(f(v))| ≤ K` for every edge `uv`, that is, adjacent
vertices are at `ℓ¹` (grid) distance at most `K`?

This is Miller and Orlin's EDGE LENGTH problem ("Input: Graph G, integer k. Question: Is
B₂(G) ≤ k?", where `B₂(G)` is the minimum, over one-to-one maps `f : V(G) → ℤ²`, of the maximum
`L₁` distance between `f(x)` and `f(y)` over the edges `xy`), the two-dimensional analogue of
BANDWIDTH ([GT40], `BandwidthWanted`). It stays NP-complete for `K = 1` and `G` a tree (Bhatt and
Cosmadakis; `UnitLengthTreeGridEmbeddingWanted`).

The instance and the well-formedness condition are those of BANDWIDTH (`BandwidthDefs`):
vertex count `n` (vertices `Fin n`), simple edge list, bound, checked by `Bandwidth.WellFormed`.
Miller and Orlin's `k` is any integer; `K : ℕ` covers every nonnegative bound (a negative bound is
a trivial no-instance), and for `K = 0` the answer is yes exactly for edgeless graphs. No upper
bound on `K` is imposed, as in `BandwidthWanted`; for `K ≥ n - 1` the answer is always yes for a
well-formed instance. The lattice points are MathlibExt's `StatMech.Lattice.Site 2 =
Fin 2 → ℤ`, the sites of `hypercubicLattice 2`, and the distance is the `ℓ¹` distance
`∑ j, |p j - q j|` that defines adjacency there.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the remaining hardness obligation: a polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`). Membership in NP is proved
in `CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthMemNP`.
-/

/-- **SAT reduces to 2-DIMENSIONAL BANDWIDTH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Miller and Orlin (1985); Bhatt and Cosmadakis (1987). -/
public theorem_wanted satDec_polyManyOneRed_twoDimensionalBandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoDimensionalBandwidthDec

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth
