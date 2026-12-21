/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BipartiteCrossingNumberMemNP
import Mathlib.Data.List.Permutation

/-!
# Bipartite crossing number: multiplicities and malformed inputs

The verifier test follows `CSLibExtTest.Complexity.NPComplete.MultipurposeOpenShopMakespanMemNP`:
use the public theorem to extract a single verifier for a yes-instance and a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.BipartiteCrossingNumberMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber
open MetaMathlibExt.Complexity.NPComplete.OneSidedCrossingMinimization (crossings)

-- Double both edges out of vertex 0 in K₂,₂. Each of the four drawings has two crossings.
private def drawing (k : ℕ) : BipartiteCrossingNumberInstance :=
  ([0, 1], [2, 3], [(0, 2), (0, 2), (0, 3), (0, 3), (1, 2), (1, 3)], k)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (drawing 2)).length ∧ R (bitEncode (drawing 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (drawing 1)).length →
      R (bitEncode (drawing 1), w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := bipartiteCrossingNumber_mem_NP
  refine ⟨p, R, hR, (spec _).mp ?_, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  · simp only [bipartiteCrossingNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by unfold WellFormed; decide, [0, 1], [2, 3], .refl _, .refl _, by decide⟩
  · have bad := (spec _).mpr ⟨w, hw, h⟩
    simp only [bipartiteCrossingNumberDec, bitDecode_bitEncode, decide_eq_true_eq] at bad
    obtain ⟨-, u, v, hu, hv, hk⟩ := bad
    have count : crossings u v (drawing 1).2.2.1 = 2 := by
      rcases List.perm_pair.mp hu with rfl | rfl <;>
        rcases List.perm_pair.mp hv with rfl | rfl <;> decide
    rw [count] at hk
    exact (by decide : ¬ 2 ≤ (drawing 1).2.2.2) hk

-- Permuting the first layer alone can remove a crossing.
example : BipartiteCrossingNumberFeasible ([5, 7], [6, 8], [(5, 8), (7, 6)], 0) :=
  ⟨[7, 5], [6, 8], .swap _ _ _, .refl _, by decide⟩

-- Repeated vertices and missing endpoints are invalid, even with no crossings.
example : ¬ WellFormed ([0, 0], [], [], 0) := by unfold WellFormed; decide
example : ¬ WellFormed ([0], [1], [(0, 2)], 0) := by unfold WellFormed; decide

example : bipartiteCrossingNumberDec [] = false := by
  rw [bipartiteCrossingNumberDec]
  rfl

end CSLibExtTest.Complexity.NPComplete.BipartiteCrossingNumberMemNP
