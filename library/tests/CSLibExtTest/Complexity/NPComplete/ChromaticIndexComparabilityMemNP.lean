/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticIndexComparabilityMemNP

/-!
# Tests for CHROMATIC INDEX for comparability graphs in NP

Two vertices and no edge form a comparability graph, so one color answers yes. The bound `K = 0`
makes the same graph a no-instance. A reversed duplicate is not a simple edge list.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChromaticIndexComparabilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability

example : chromaticIndexComparabilityDec
    (bitEncode ((2, [], 1) : EdgeColoring.EdgeColoringInstance)) = true := by
  classical
  simp only [chromaticIndexComparabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨List.nodup_nil, by simp⟩, ⟨fun _ _ => False,
    { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }, fun u v => ?_⟩, Nat.one_pos⟩,
    [], rfl, by simp, by simp⟩
  simp [Cslib.Complexity.Karp.edgeGraph]

example : chromaticIndexComparabilityDec
    (bitEncode ((2, [], 0) : EdgeColoring.EdgeColoringInstance)) = false := by
  classical
  simp [chromaticIndexComparabilityDec, WellFormed]

example : chromaticIndexComparabilityDec
    (bitEncode ((2, [(0, 1), (1, 0)], 2) : EdgeColoring.EdgeColoringInstance)) = false := by
  classical
  simp [chromaticIndexComparabilityDec, WellFormed, EdgeColoring.WellFormed]

example : chromaticIndexComparabilityDec ∈ Cslib.Complexity.NP :=
  chromaticIndexComparability_mem_NP

end CSLibExtTest.Complexity.NPComplete.ChromaticIndexComparabilityMemNP
