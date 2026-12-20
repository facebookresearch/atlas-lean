/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CHROMATIC INDEX of k-regular comparability graphs (fixed k ≥ 3) is NP-complete

Source:
L. Cai and J. A. Ellis, "NP-completeness of edge-colouring some restricted graphs", Discrete
Applied Mathematics 30(1) (1991), 15-27, doi:10.1016/0166-218X(91)90010-T;
restated in E. Galby, P. T. Lima, D. Paulusma and B. Ries, "Classifying k-Edge Colouring for
H-free graphs", Information Processing Letters 146 (2019), 39-43,
doi:10.1016/j.ipl.2019.02.006 (arXiv:1810.04379), Section 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

/-!
# CHROMATIC INDEX of k-regular comparability graphs (fixed k ≥ 3) is NP-complete

Fix an integer `k ≥ 3`. An instance is a `k`-regular comparability graph `G = (V, E)`. The
question is whether the edges of `G` can be colored with `k` colors so that edges sharing an
endpoint get different colors. Cai and Ellis (1991) proved this NP-complete; Galby, Lima,
Paulusma and Ries (2019) restate it: "Cai and Ellis proved that for every `k ≥ 3`, `k`-Edge
Colouring is NP-complete for `k`-regular comparability graphs."

This is CHROMATIC INDEX of `k`-regular graphs
(`MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular`) restricted to comparability
graphs. The instance type, the graph, the well-formedness conditions (simple edge list,
`k`-regular) and the question are that module's; this module adds only the comparability
condition to `WellFormed`.

A comparability graph is a graph whose edges are exactly the comparable pairs of some partial
order on its vertices: `ComparabilityGraphSandwich.IsComparabilityGraph` (from COMPARABILITY
GRAPH SANDWICH, `WantedExt.Complexity.NPComplete.ComparabilityGraphSandwichWanted`), stated with
a strict partial order `r` (Mathlib's `IsStrictOrder`): `u` and `v` are adjacent exactly when
`r u v` or `r v u`. Orienting each edge `uv` as `u → v` when `r u v` is then a transitive
orientation of `G`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the hardness half of NP-completeness described in `WantedExt/README.md`: a
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityMemNP`; `WellFormed` and
`chromaticIndexRegularComparabilityDec` live in
`CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityDefs`.
-/

/-- **SAT reduces to CHROMATIC INDEX of k-regular comparability graphs for every fixed `k ≥ 3`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cai and Ellis (1991); Galby, Lima, Paulusma and Ries
(2019). -/
public theorem_wanted satDec_polyManyOneRed_chromaticIndexRegularComparability (k : ℕ)
    (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (chromaticIndexRegularComparabilityDec k)

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability
