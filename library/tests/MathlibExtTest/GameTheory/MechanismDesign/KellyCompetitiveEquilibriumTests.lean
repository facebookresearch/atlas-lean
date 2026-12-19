/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.KellyCompetitiveEquilibrium
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum

/-!
# Tests for the existence and uniqueness of Kelly competitive equilibria

* Two users with linear utilities `2x` and `x` share a unit of capacity. The theorem gives a
  price-taking competitive equilibrium, and the bids `(2, 0)` are one: the price is `2`, and the
  first user receives the whole unit.
* Two users with the strictly concave utility `log (1 + x)` share two units. The bids
  `(1/2, 1/2)` are a price-taking competitive equilibrium, with price `1/2` and one unit each,
  and by the theorem every price-taking competitive equilibrium equals it.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.KellyCompetitiveEquilibrium

open Set
open MathlibExt.GameTheory.MechanismDesign.Kelly
open MathlibExt.GameTheory.MechanismDesign.Kelly.Model
open scoped NNReal

theorem isAdmissibleUtility_const_mul {c : ℝ} (hc : 0 < c) :
    IsAdmissibleUtility (fun x : ℝ => c * x) := by
  refine ⟨⟨convex_Ici 0, fun x _ y _ a b _ _ _ => ?_⟩, fun x _ y _ hxy => ?_,
    (differentiable_id.const_mul c).differentiableOn⟩
  · simp only [smul_eq_mul]
    apply le_of_eq
    ring
  · exact mul_lt_mul_of_pos_left hxy hc

/-- Linear utilities `2x` and `x`, and one unit of capacity. -/
noncomputable def linearModel : Model (Fin 2) where
  capacity := 1
  capacity_pos := one_pos
  utility := fun i x => if i = 0 then 2 * x else x

theorem linearModel_admissible (i : Fin 2) : IsAdmissibleUtility (linearModel.utility i) := by
  fin_cases i
  · simpa [linearModel] using isAdmissibleUtility_const_mul (c := 2) (by norm_num)
  · simpa [linearModel] using isAdmissibleUtility_const_mul (c := 1) (by norm_num)

example : ∃ b, linearModel.IsPriceTakingEquilibrium b :=
  (linearModel.exists_isPriceTakingEquilibrium_and_unique linearModel_admissible).1

/-- The bids `(2, 0)`. -/
def linearBids (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 0

theorem linearBids_total : totalBid linearBids = 2 := by
  norm_num [totalBid, linearBids, Fin.sum_univ_two]

example : linearModel.IsPriceTakingEquilibrium linearBids := by
  have hprice : linearModel.price linearBids = 2 := by
    norm_num [price, linearModel, linearBids_total]
  refine ⟨by rw [hprice]; norm_num, fun i w => ?_⟩
  rw [hprice]
  fin_cases i
  · norm_num [payoff, allocation, linearModel, linearBids, linearBids_total]
    linarith [show (2 : ℝ) * ((w : ℝ) / 2) = w by ring]
  · norm_num [payoff, allocation, linearModel, linearBids, linearBids_total]

theorem strictConcaveOn_log_one_add : StrictConcaveOn ℝ (Ici 0) (fun x : ℝ => Real.log (1 + x)) :=
  (strictConcaveOn_log_Ioi.translate_right 1).subset
    (fun x (hx : 0 ≤ x) => show (0 : ℝ) < 1 + x by linarith) (convex_Ici 0)

theorem isAdmissibleUtility_log_one_add : IsAdmissibleUtility (fun x : ℝ => Real.log (1 + x)) := by
  refine ⟨strictConcaveOn_log_one_add.concaveOn, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy => ?_,
    fun x (hx : 0 ≤ x) => ?_⟩
  · exact Real.log_lt_log (by linarith) (by linarith)
  · exact ((differentiableAt_const _).add differentiableAt_id).log
      (by linarith : (1 : ℝ) + x ≠ 0) |>.differentiableWithinAt

/-- The utility `log (1 + x)` for both users, and two units of capacity. -/
noncomputable def logModel : Model (Fin 2) where
  capacity := 2
  capacity_pos := two_pos
  utility := fun _ x => Real.log (1 + x)

/-- The bids `(1/2, 1/2)`. -/
noncomputable def halfBids (_ : Fin 2) : ℝ≥0 := 1 / 2

theorem halfBids_total : totalBid halfBids = 1 := by
  norm_num [totalBid, halfBids, Fin.sum_univ_two]

theorem halfBids_isPriceTakingEquilibrium : logModel.IsPriceTakingEquilibrium halfBids := by
  have hprice : logModel.price halfBids = 1 / 2 := by
    norm_num [price, logModel, halfBids_total]
  refine ⟨by rw [hprice]; norm_num, fun i w => ?_⟩
  rw [hprice]
  have halloc : logModel.allocation halfBids i = 1 := by
    norm_num [allocation, logModel, halfBids, halfBids_total]
  have hw : (0 : ℝ) ≤ w := w.2
  rw [payoff, halloc]
  simp only [logModel, halfBids]
  -- `log (1 + 2w) - log 2 = log ((1 + 2w)/2) ≤ (1 + 2w)/2 - 1`
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + 2 * w) / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have e : (w : ℝ) / (1 / 2) = 2 * w := by ring
  rw [e]
  norm_num at h ⊢
  linarith

example (b : Fin 2 → ℝ≥0) (hb : logModel.IsPriceTakingEquilibrium b) : b = halfBids :=
  (logModel.exists_isPriceTakingEquilibrium_and_unique fun _ => isAdmissibleUtility_log_one_add).2
    (fun _ => strictConcaveOn_log_one_add) b halfBids hb halfBids_isPriceTakingEquilibrium

end MathlibExtTest.GameTheory.MechanismDesign.KellyCompetitiveEquilibrium
