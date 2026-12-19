/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-! ### An additive valuation on three goods -/

private def weights : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 3

private noncomputable def additive (S : Finset (Fin 3)) : ℝ := ∑ j ∈ S, weights j

private theorem weights_nonneg (j : Fin 3) : 0 ≤ weights j := by
  unfold weights; split <;> norm_num

private theorem additive_isGrossSubstitutes : IsGrossSubstitutes additive :=
  isGrossSubstitutes_sum weights

private theorem additive_monotone : Monotone additive := fun _ _ hST =>
  sum_le_sum_of_subset_of_nonneg hST fun j _ _ => weights_nonneg j

private theorem additive_empty : additive ∅ = 0 := sum_empty

/-- The marginal value of good `2` is the same over `{0}` and `{0, 1}`, as the theorem allows:
`6 - 3 ≤ 4 - 1`. -/
example : additive (insert 2 {0, 1}) - additive {0, 1} ≤ additive (insert 2 {0}) - additive {0} :=
  additive_isGrossSubstitutes.diminishing_marginal additive_monotone (by decide) (by decide)

example : additive (insert 2 {0, 1}) - additive {0, 1} = 3 ∧
    additive (insert 2 {0}) - additive {0} = 3 := by
  constructor <;> simp [additive, weights]

/-- The additive valuation is XOS; the supporting clause of the grand bundle prices good `2`
at no more than its value `3`. -/
example : ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ T, ∑ j ∈ T, w j ≤ additive T) ∧
    ∑ j ∈ univ, w j = 6 ∧ w 2 ≤ 3 := by
  obtain ⟨w, hw0, hwle, hweq⟩ :=
    additive_isGrossSubstitutes.isXOS additive_empty additive_monotone univ
  have h6 : additive univ = 6 := by
    rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp [additive, weights]
    norm_num
  have h3 : additive {2} = 3 := by simp [additive, weights]
  refine ⟨w, hw0, hwle, hweq.trans h6, ?_⟩
  simpa [h3] using hwle {2}

/-- A clause may be tight on one singleton without vanishing on the other goods. Here the
original additive weights support `{0}` and still give good `2` positive weight. -/
example : (∀ T, ∑ j ∈ T, weights j ≤ additive T) ∧
    (∑ j ∈ ({0} : Finset (Fin 3)), weights j) = additive {0} ∧
      (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∧ 0 < weights 2 := by
  exact ⟨fun _ => le_rfl, rfl, by decide, by norm_num [weights]⟩

/-! ### Normalization is needed for XOS -/

/-- Shifting by a constant changes no demand, so `1 + additive` is monotone gross substitutes
with diminishing marginal values, yet it is not normalized and hence not XOS. -/
example : IsGrossSubstitutes (fun S => 1 + additive S) ∧ Monotone (fun S => 1 + additive S) ∧
    ¬ IsXOS (fun S => 1 + additive S) := by
  have hdem : ∀ p, demand (fun S => 1 + additive S) p = demand additive p := by
    intro p
    ext S
    simp only [demand, Set.mem_ofPred_eq]
    exact forall_congr' fun T => by constructor <;> intro h <;> linarith
  refine ⟨fun p q hp hpq S hS => ?_, fun S T hST => by simpa using additive_monotone hST,
    fun h => ?_⟩
  · rw [hdem] at hS ⊢
    exact additive_isGrossSubstitutes p q hp hpq S hS
  · have := h.map_empty
    simp [additive_empty] at this

/-! ### Monotonicity is needed for diminishing marginal values -/

/-- Nonmonotone complements: every nonempty bundle has negative value, the pair less so. -/
private def complements (S : Finset Bool) : ℝ :=
  if S = ∅ then 0 else if S = {true, false} then -1 else -5

private theorem complements_empty : complements ∅ = 0 := by simp [complements]

private theorem complements_le_zero (S : Finset Bool) : complements S ≤ 0 := by
  unfold complements; split_ifs <;> norm_num

private theorem complements_le_of_ne {S : Finset Bool} (hS : S ≠ ∅) : complements S ≤ -1 := by
  unfold complements; split_ifs with h <;> first | exact absurd h hS | norm_num

/-- At nonnegative prices only the empty bundle is demanded, so gross substitutes hold. -/
private theorem complements_isGrossSubstitutes : IsGrossSubstitutes complements := by
  intro p q hp hpq S hS
  have hS0 : S = ∅ := by
    by_contra hne
    have h := hS ∅
    have hsum : 0 ≤ ∑ j ∈ S, p j := sum_nonneg fun j _ => hp j
    rw [complements_empty, sum_empty, sub_zero] at h
    linarith [complements_le_of_ne hne]
  refine ⟨∅, fun T => ?_, fun j hj => by simp [hS0] at hj⟩
  have hsum : 0 ≤ ∑ j ∈ T, q j := sum_nonneg fun j _ => (hp j).trans (hpq j)
  rw [complements_empty, sum_empty, sub_zero]
  linarith [complements_le_zero T]

/-- Gross substitutes without monotonicity do not give diminishing marginal values: good
`false` adds `-5` to the empty bundle but `4` to `{true}`. -/
example : IsGrossSubstitutes complements ∧ ¬ Monotone complements ∧
    complements (insert false {true}) - complements {true} >
      complements (insert false ∅) - complements ∅ := by
  have e1 : (insert false {true} : Finset Bool) = {true, false} := by decide
  have e2 : ({true} : Finset Bool) ≠ {true, false} := by decide
  have e3 : ({false} : Finset Bool) ≠ {true, false} := by decide
  refine ⟨complements_isGrossSubstitutes, fun h => ?_, ?_⟩
  · have := h (empty_subset ({true} : Finset Bool))
    simp [complements, e2] at this
    norm_num at this
  · rw [e1, insert_empty]
    simp [complements, e2, e3]
    norm_num

#print axioms IsGrossSubstitutes.diminishing_marginal
#print axioms IsGrossSubstitutes.isXOS

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
