/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OpenShopSchedulingMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# Tests of open-shop NP membership at zero-duration tasks
-/

namespace CSLibExtTest.Complexity.NPComplete.OpenShopSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling (WellFormed taskLength)

-- An empty interval may sit strictly inside a nonempty one in the same job.
private def nested : OpenShopSchedulingInstance := (2, [[2, 0]], 2)

private theorem accepts_nested : openShopSchedulingDec (bitEncode nested) = true := by
  classical
  simp only [openShopSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed nested; decide, ![![0], ![1]],
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _, by unfold taskLength; decide,
    ?_, by unfold taskLength; decide⟩
  intro j p q h
  rw [Set.Ico_disjoint_Ico]
  fin_cases j
  fin_cases p <;> fin_cases q <;> first | contradiction | decide

-- On one processor even three empty tasks cannot share the two possible starts `0` and `1`.
private def crowded : OpenShopSchedulingInstance := (1, [[0], [0], [0]], 1)

private theorem rejects_crowded : openShopSchedulingDec (bitEncode crowded) ≠ true := by
  classical
  simp only [Ne, crowded, openShopSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨-, σ, hinj, -, -, hd⟩
  have h (j : Fin 3) : σ 0 j ≤ 1 := (Nat.le_add_right _ _).trans (hd 0 j)
  have h₀₁ := (hinj 0).ne (show (0 : Fin 3) ≠ 1 by decide)
  have h₀₂ := (hinj 0).ne (show (0 : Fin 3) ≠ 2 by decide)
  have h₁₂ := (hinj 0).ne (show (1 : Fin 3) ≠ 2 by decide)
  have := h 0
  have := h 1
  have := h 2
  omega

-- The same polynomial-time verifier distinguishes the two instances with its witness bound.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    ∀ i ∈ [nested, crowded], (∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧
      v (bitEncode i, w) = true) ↔ i = nested := by
  obtain ⟨p, v, hv, h⟩ := openShopScheduling_mem_NP
  refine ⟨p, v, hv, fun i hi => ?_⟩
  rw [← h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simp [accepts_nested]
  · simp [rejects_crowded, show crowded ≠ nested by decide]

end CSLibExtTest.Complexity.NPComplete.OpenShopSchedulingMemNP
