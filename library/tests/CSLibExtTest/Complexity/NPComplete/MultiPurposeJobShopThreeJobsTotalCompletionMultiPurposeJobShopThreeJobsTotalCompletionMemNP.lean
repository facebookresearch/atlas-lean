/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionMultiPurposeJobShopThreeJobsTotalCompletionMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Tests for NP membership of the three-job multipurpose-machine job shop -/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation MPMWellFormed)

private def instanceAt (machines budget : ℕ) : MPMJobShopInstance :=
  (machines, [[(2, [1, 2]), (0, [2]), (1, [1])], [(1, [1]), (2, [2])], [(3, [3])]], budget)

private def machine (t : Operation (instanceAt 3 11)) : ℕ :=
  match t.1.val, t.2.val with
  | 0, 2 | 1, 0 => 1
  | 2, _ => 3
  | _, _ => 2

-- Job zero uses machine two for a zero-length operation during job one’s run.
private def start (t : Operation (instanceAt 3 11)) : ℕ :=
  match t.1.val, t.2.val with
  | 0, 1 | 0, 2 => 3
  | 1, 1 => 2
  | _, _ => 0

private def completion (j : Fin (instanceAt 3 11).2.1.length) : ℕ :=
  if j.val = 2 then 3 else 4

private theorem accepts :
    multiPurposeJobShopThreeJobsTotalCompletionDec (bitEncode (instanceAt 3 11)) = true := by
  have h : multiPurposeJobShopThreeJobsTotalCompletionDec (bitEncode (instanceAt 3 11)) =
      true ↔ WellFormed (instanceAt 3 11) ∧
        MultiPurposeJobShopThreeJobsTotalCompletionFeasible (instanceAt 3 11) := by
    classical
    simp only [multiPurposeJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode,
      decide_eq_true_eq]
  apply h.mpr
  constructor
  · simp [WellFormed, MPMWellFormed, instanceAt, or_imp, and_imp, forall_and]
  · refine ⟨machine, start, ⟨?_, ?_, ?_⟩, completion, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · decide

-- Each job can finish within the budget on its own machine, but their total is at least nine.
private def overBudget : MPMJobShopInstance :=
  (3, [[(3, [1])], [(2, [2])], [(4, [3])]], 8)

private theorem rejectsBound :
    multiPurposeJobShopThreeJobsTotalCompletionDec (bitEncode overBudget) = false := by
  classical
  simp only [multiPurposeJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, _, s, _, C, hC, hK⟩
  have h₀ : C ⟨0, by decide⟩ = s ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 3 := hC _ _ rfl
  have h₁ : C ⟨1, by decide⟩ = s ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 2 := hC _ _ rfl
  have h₂ : C ⟨2, by decide⟩ = s ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩ + 4 := hC _ _ rfl
  have hsub := Finset.sum_le_sum_of_subset (f := C) (Finset.subset_univ
    ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin overBudget.2.1.length)))
  rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff])]
    at hsub
  have : _ ≤ 8 := hsub.trans hK
  omega

private theorem rejectsMachineCount :
    multiPurposeJobShopThreeJobsTotalCompletionDec (bitEncode (instanceAt 2 10)) = false := by
  classical
  simp only [multiPurposeJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  exact fun h => (by decide : (2 : ℕ) ≠ 3) h.1.1.1

private theorem rejectsEmpty : multiPurposeJobShopThreeJobsTotalCompletionDec [] = false := rfl

example : ∃ (p : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime verify ∧
    (∃ w, w.length ≤ p.eval (bitEncode (instanceAt 3 11)).length ∧
      verify (bitEncode (instanceAt 3 11), w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode overBudget).length →
      verify (bitEncode overBudget, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (instanceAt 2 10)).length →
      verify (bitEncode (instanceAt 2 10), w) = false) ∧
    ∀ w, w.length ≤ p.eval 0 → verify ([], w) = false := by
  obtain ⟨p, verify, hpoly, h⟩ := multiPurposeJobShopThreeJobsTotalCompletion_mem_NP
  refine ⟨p, verify, hpoly, (h _).mp accepts, ?_, ?_, ?_⟩
  · intro w hw
    rw [Bool.eq_false_iff]
    exact fun hv => by simpa [rejectsBound] using (h _).mpr ⟨w, hw, hv⟩
  · intro w hw
    rw [Bool.eq_false_iff]
    exact fun hv => by simpa [rejectsMachineCount] using (h _).mpr ⟨w, hw, hv⟩
  · intro w hw
    rw [Bool.eq_false_iff]
    exact fun hv => by simpa [rejectsEmpty] using (h []).mpr ⟨w, hw, hv⟩

end CSLibExtTest.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
