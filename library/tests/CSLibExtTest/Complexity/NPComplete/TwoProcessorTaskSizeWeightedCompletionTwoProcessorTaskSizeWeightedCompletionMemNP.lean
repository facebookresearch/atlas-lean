/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import
  CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionTwoProcessorTaskSizeWeightedCompletionMemNP

/-!
# Tests for two-processor weighted completion time
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

open BitstringEncoding

-- The same verifier accepts every feasible, well-formed instance and rejects both
-- malformed encodings and decoded instances with no feasible schedule.
example :
    ∃ (p : Polynomial ℕ) (r : List Bool × List Bool → Bool),
      Cslib.Complexity.IsPolyTime r ∧
      (∀ i : TwoProcessorTaskSizeWeightedCompletionInstance,
        (∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ r (bitEncode i, w)) ↔
          WellFormed i ∧ TwoProcessorTaskSizeWeightedCompletionFeasible i) ∧
      ∀ x, bitDecode (α := TwoProcessorTaskSizeWeightedCompletionInstance) x = none →
        ∀ w : List Bool, w.length ≤ p.eval x.length → r (x, w) = false := by
  obtain ⟨p, r, hr, h⟩ := twoProcessorTaskSizeWeightedCompletion_mem_NP
  refine ⟨p, r, hr, ?_, ?_⟩
  · intro i
    rw [← h]
    simp [twoProcessorTaskSizeWeightedCompletionDec, bitDecode_bitEncode]
  · intro x hx w hw
    by_contra! he
    have yes := (h x).mpr ⟨w, hw, by simpa using he⟩
    simp [twoProcessorTaskSizeWeightedCompletionDec, hx] at yes

-- Both tasks can run from time zero. Their weighted costs are six and five.
example :
    let x := bitEncode ((([(2, 1), (5, 1)], 11), [3, 1]) :
      TwoProcessorTaskSizeWeightedCompletionInstance)
    ∃ (p : Polynomial ℕ) (r : List Bool × List Bool → Bool),
      Cslib.Complexity.IsPolyTime r ∧
      (∀ y, twoProcessorTaskSizeWeightedCompletionDec y ↔
        ∃ w : List Bool, w.length ≤ p.eval y.length ∧ r (y, w)) ∧
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ r (x, w) := by
  obtain ⟨p, r, hr, h⟩ := twoProcessorTaskSizeWeightedCompletion_mem_NP
  refine ⟨p, r, hr, h, (h _).mp ?_⟩
  simp only [twoProcessorTaskSizeWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, TwoProcessorTaskSizeTotalCompletion.WellFormed],
    fun _ => 0, ?_, ?_⟩
  · intro t
    rw [Finset.sum_filter]
    erw [Fin.sum_univ_two]
    change (if 0 ≤ t ∧ t < 2 then 1 else 0) + (if 0 ≤ t ∧ t < 5 then 1 else 0) ≤ 2
    split_ifs <;> decide
  · erw [Fin.sum_univ_two]
    decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion
