/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKHardness
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM K-CONNECTED SUBGRAPH for fixed K ≥ 2 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK

/-- **MINIMUM K-CONNECTED SUBGRAPH for fixed `K ≥ 2` is NP-complete.** For every natural number
`K ≥ 2`, this decision problem over bitstrings, with the connectivity fixed to `K`, belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it. An instance is a
simple graph `G` on the vertices `0, …, n - 1` with `n ≥ K`, given by `n` and a list of its `e`
edges without loops or repeated edges, and an integer `B` with `1 ≤ B ≤ e`, and the question is
whether `G` has a spanning subgraph with at most `B` edges that stays connected after the removal of
any set of fewer than `K` vertices; bitstrings that encode no such instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT31] MINIMUM K-CONNECTED SUBGRAPH, p. 198, comment
(reference: Chung and Graham, 1977). -/
public theorem minimumKConnectedSubgraphFixedK_npComplete (K : ℕ) (hK : 2 ≤ K) :
    Cslib.Complexity.NPComplete (minimumKConnectedSubgraphFixedKDec K) :=
  Cslib.Complexity.NPComplete.mk (minimumKConnectedSubgraphFixedK_mem_NP K hK)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_minimumKConnectedSubgraphFixedK K hK))

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK
