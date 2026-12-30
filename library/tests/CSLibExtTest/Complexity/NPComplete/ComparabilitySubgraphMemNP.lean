/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphMemNP

/-!
# Tests for COMPARABILITY SUBGRAPH in NP

The path `0 - 1 - 2` is a comparability graph (direct both edges away from `1`), so the bound
`K = 2` answers yes. The bound `K = 0`, a bound above the number of edges, and an edge listed in
both directions make malformed instances, which are no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.ComparabilitySubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph

example : comparabilitySubgraphDec
    (bitEncode ((3, [(0, 1), (1, 2)], 2) : ComparabilitySubgraphInstance)) = true := by
  classical
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : ComparabilitySubgraphInstance) := by
    unfold WellFormed
    decide
  have hf : ComparabilitySubgraphFeasible
      ((3, [(0, 1), (1, 2)], 2) : ComparabilitySubgraphInstance) := by
    refine ⟨[(0, 1), (1, 2)], List.Sublist.refl _, le_refl _,
      fun u v => ((u : ℕ), (v : ℕ)) ∈ [(1, 0), (1, 2)],
      { irrefl := by decide, trans := by decide }, fun u v => ?_⟩
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert u v
    decide
  simp [comparabilitySubgraphDec, bitDecode_bitEncode, hw, hf]

example : comparabilitySubgraphDec
    (bitEncode ((3, [(0, 1), (1, 2)], 0) : ComparabilitySubgraphInstance)) = false := by
  classical
  simp [comparabilitySubgraphDec, WellFormed]

example : comparabilitySubgraphDec
    (bitEncode ((3, [(0, 1), (1, 2)], 3) : ComparabilitySubgraphInstance)) = false := by
  classical
  simp [comparabilitySubgraphDec, WellFormed]

example : comparabilitySubgraphDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : ComparabilitySubgraphInstance)) = false := by
  classical
  simp [comparabilitySubgraphDec, WellFormed]

example : comparabilitySubgraphDec ∈ Cslib.Complexity.NP :=
  comparabilitySubgraph_mem_NP

end CSLibExtTest.Complexity.NPComplete.ComparabilitySubgraphMemNP
