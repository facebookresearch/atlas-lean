/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.SequentialPostedPrice

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice
open Set

/-! Two sequential bidders at a price of 3 with bids 3 and 5: the tie decision at the price
decides who buys. -/

-- Ties accepted: the first bidder buys at its bid of exactly 3.
example : alloc (Ici (3 : ℝ)) ![3, 5] 0 = 1 := by norm_num [alloc_fin_two_zero]
example : alloc (Ici (3 : ℝ)) ![3, 5] 1 = 0 := by norm_num [alloc_fin_two_one]
example : welfare (Ici (3 : ℝ)) ![3, 5] = 3 := by norm_num [welfare_fin_two]
example : revenue 3 (Ici (3 : ℝ)) ![3, 5] = 3 := by
  rw [revenue_eq, ite_eq_left ⟨0, by norm_num⟩]

-- Ties rejected: the first bidder declines and the second buys.
example : alloc (Ioi (3 : ℝ)) ![3, 5] 0 = 0 := by norm_num [alloc_fin_two_zero]
example : alloc (Ioi (3 : ℝ)) ![3, 5] 1 = 1 := by norm_num [alloc_fin_two_one]
example : welfare (Ioi (3 : ℝ)) ![3, 5] = 5 := by norm_num [welfare_fin_two]

-- Same price and the same revenue, different welfare: the prophet bound is a welfare bound.
example : revenue 3 (Ioi (3 : ℝ)) ![3, 5] = 3 ∧ welfare (Ioi (3 : ℝ)) ![3, 5] ≠
    revenue 3 (Ioi (3 : ℝ)) ![3, 5] := by
  have hr : revenue 3 (Ioi (3 : ℝ)) ![3, 5] = 3 := by
    rw [revenue_eq, ite_eq_left ⟨1, by norm_num⟩]
  refine ⟨hr, ?_⟩
  rw [hr, welfare_fin_two]
  norm_num

-- Nobody reaches the price: the item stays unsold, welfare and revenue are zero.
example : welfare (Ici (3 : ℝ)) ![1, 2] = 0 := by norm_num [welfare_fin_two]
example : revenue 3 (Ici (3 : ℝ)) ![1, 2] = 0 := by
  rw [revenue_eq, ite_eq_right]
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num at hi

-- A zero price with ties accepted: a zero bid buys and the revenue is zero.
example : alloc (Ici (0 : ℝ)) ![0, 0] 0 = 1 := by norm_num [alloc_fin_two_zero]
example : revenue 0 (Ici (0 : ℝ)) ![0, 0] = 0 := by
  rw [revenue_eq]
  simp

-- The allocation is feasible: it is the unit vector of the first accepting bidder.
example : alloc (Ici (3 : ℝ)) ![3, 5] = Pi.single 0 1 :=
  alloc_eq_single ⟨by norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩

/-! Misreports through the actual mechanism. -/

-- A bidder with value 2 below the price 3 who overbids 4 buys at 3 and loses 1; truth gives 0.
example : (mechanism (ι := Fin 2) 3 (Ici 3)).utility 0 2 ![4, 0] = -1 := by
  change 2 * alloc _ _ 0 - 3 * alloc _ _ 0 = -1
  norm_num [alloc_fin_two_zero]

example : (mechanism (ι := Fin 2) 3 (Ici 3)).utility 0 2 ![2, 0] = 0 := by
  change 2 * alloc _ _ 0 - 3 * alloc _ _ 0 = 0
  norm_num [alloc_fin_two_zero]

-- The general theorem covers these and every other deviation, for both tie decisions.
example : (mechanism (ι := Fin 2) 3 (Ici 3)).IsDSIC :=
  mechanism_isDSIC Ioi_subset_Ici_self subset_rfl
example : (mechanism (ι := Fin 2) 3 (Ioi 3)).IsDSIC :=
  mechanism_isDSIC subset_rfl Ioi_subset_Ici_self
example : (mechanism (ι := Fin 3) 3 (Ioi 3)).IsIndividuallyRational :=
  mechanism_isIndividuallyRational Ioi_subset_Ici_self

-- An acceptance set outside `[p, ∞)` breaks individual rationality: value 2 buys at price 3.
example : ¬ (mechanism (ι := Fin 1) 3 (Ici 2)).IsIndividuallyRational := by
  intro h
  have h' := h 0 2 0 (by norm_num) (fun _ => le_rfl)
  change 0 ≤ 2 * alloc _ _ 0 - 3 * alloc _ _ 0 at h'
  have ha : alloc (Ici (2 : ℝ)) (Function.update (0 : Fin 1 → ℝ) 0 2) 0 = 1 := by
    rw [alloc_update_self, ite_eq_left ⟨by norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩]
  rw [ha] at h'
  norm_num at h'

/-! Pricing from the bidder's own report is not a posted price: charging half the own bid
rewards underbidding. -/

private noncomputable def halfOwnBid :
    QuasilinearMechanism (Fin 1) (singleItemAllocations (Fin 1)) where
  alloc _ := Pi.single 0 1
  pay b := Pi.single 0 (b 0 / 2)
  alloc_mem _ _ := Or.inr ⟨0, rfl⟩

example : ¬ halfOwnBid.IsDSIC := by
  intro h
  have h' := h 0 4 0 0 (by norm_num) le_rfl (fun _ => le_rfl)
  simp [QuasilinearMechanism.utility, halfOwnBid] at h'
  norm_num at h'

/-! The prophet bound and its sharpness on the two-prize instance with `ε = 1/2`: the expected
maximum is `3/2`, and no acceptance set earns more than `1`. -/

private noncomputable def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

example : let μ := ProbabilityTheory.bernoulliMeasure ((half : ℝ)⁻¹) 0 half
    (∫ x, max (1 : ℝ) x ∂μ) = 3 / 2 ∧ ∀ A : Set ℝ, (∫ x, welfare A ![1, x] ∂μ) ≤ 1 := by
  have h := welfare_two_prize_le_one half (by norm_num [half])
  refine ⟨?_, h.2⟩
  rw [h.1]
  norm_num [half]

-- No factor above one half: for `c = 0.51` some instance defeats every acceptance set.
example : ∃ (ε : Icc (0 : ℝ) 1), 0 < (ε : ℝ) ∧
    let μ := ProbabilityTheory.bernoulliMeasure ((ε : ℝ)⁻¹) 0 ε
    ∀ A : Set ℝ, (∫ x, welfare A ![1, x] ∂μ) < 0.51 * ∫ x, max (1 : ℝ) x ∂μ :=
  half_is_sharp (by norm_num)

end MathlibExtTest.GameTheory.MechanismDesign.SequentialPostedPrice
