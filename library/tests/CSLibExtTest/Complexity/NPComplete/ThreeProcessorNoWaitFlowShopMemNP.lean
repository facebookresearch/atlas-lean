/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Testing the no-wait verifier guarantee with zero-duration tasks -/

namespace CSLibExtTest.ThreeProcessorNoWaitFlowShop

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
  (NoWaitFlowShopSchedulingInstance taskLength)

private def input (d : ℕ) : NoWaitFlowShopSchedulingInstance := (3, [[0, 0, 1], [1, 0, 0]], d)

-- Job zero runs through its two empty tasks at time zero; job one starts at time one.
private theorem fits : threeProcessorNoWaitFlowShopDec (bitEncode (input 2)) = true := by
  unfold input
  simp only [threeProcessorNoWaitFlowShopDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, ![![0, 1], ![0, 2], ![0, 2]], ⟨⟨by decide, by unfold taskLength; decide,
    ?_, by unfold taskLength; decide⟩, by unfold taskLength; decide⟩, by unfold taskLength; decide⟩
  · unfold WellFormed MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling.WellFormed
    decide
  · intro j p q hpq
    apply Set.disjoint_left.mpr
    intro t ht ht'
    fin_cases j <;> fin_cases p <;> fin_cases q <;>
      simp_all [taskLength, Set.mem_Ico]

-- Both jobs would have to start on the first processor at zero. This is forbidden even
-- though the first operation of job zero has length zero.
private theorem tooTight : threeProcessorNoWaitFlowShopDec (bitEncode (input 1)) = false := by
  unfold input
  simp only [threeProcessorNoWaitFlowShopDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, ⟨⟨hinj, -, -, hd⟩, -⟩, hn⟩
  have h₀ := hn 0 0 1 rfl
  have h₁ := hn 0 1 2 rfl
  have h₂ := hd 2 0
  have h₃ := hd 0 1
  have hne := (hinj 0).ne (show (0 : Fin 2) ≠ 1 by decide)
  simp [taskLength] at h₀ h₁ h₂ h₃
  omega

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (input 2)).length ∧
      v (bitEncode (input 2), w) = true) ∧
    ¬(∃ w : List Bool, w.length ≤ p.eval (bitEncode (input 1)).length ∧
      v (bitEncode (input 1), w) = true) := by
  obtain ⟨p, v, hv, h⟩ := threeProcessorNoWaitFlowShop_mem_NP
  refine ⟨p, v, hv, (h _).mp fits, ?_⟩
  rw [← h, tooTight]
  decide

end CSLibExtTest.ThreeProcessorNoWaitFlowShop
