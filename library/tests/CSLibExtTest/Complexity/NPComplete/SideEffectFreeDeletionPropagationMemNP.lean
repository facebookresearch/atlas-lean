/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationMemNP

namespace CSLibExtTest.Complexity.NPComplete.SideEffectFreeDeletionPropagationMemNP

open MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation
open MetaMathlibExt.BitstringEncoding

example : sideEffectFreeDeletionPropagationDec ∈ Cslib.Complexity.NP :=
  sideEffectFreeDeletionPropagation_mem_NP

-- Deleting the first left row preserves the second output.
private def shared : SideEffectFreeDeletionPropagationInstance :=
  ([(1, 2), (3, 2)], [(2, 4)], (1, 4))

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode shared).length ∧ v (bitEncode shared, w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval 0 → v ([], w) ≠ true) := by
  obtain ⟨p, v, hv, spec⟩ := sideEffectFreeDeletionPropagation_mem_NP
  refine ⟨p, v, hv, (spec _).mp ?_, fun w hw h => ?_⟩
  · simp only [sideEffectFreeDeletionPropagationDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by unfold WellFormed; decide, {pairTuple 0 1 1 2}, by decide, ∅,
      Finset.empty_subset _, by decide⟩
  · have hyes := (spec []).mpr ⟨w, hw, h⟩
    have hno : sideEffectFreeDeletionPropagationDec [] = false := rfl
    simp [hno] at hyes

end CSLibExtTest.Complexity.NPComplete.SideEffectFreeDeletionPropagationMemNP
