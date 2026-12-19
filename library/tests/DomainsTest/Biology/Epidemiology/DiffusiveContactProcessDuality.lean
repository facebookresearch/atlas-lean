/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.DiffusiveContactProcessDuality
import Mathlib.Tactic.NormNum

/-! # Tests for open diffusive contact process duality -/

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal
open WantedExt.Biology.Epidemiology.DiffusiveContactProcessDualityWanted

namespace DomainsTest.Biology.Epidemiology.DiffusiveContactProcessDuality

private lemma rate_matrix_of_jumps {S : Type*} [Fintype S] [DecidableEq S]
    (J : S → S → ℝ) (hJ : ∀ i j, 0 ≤ J i j) :
    IsRateMatrix (fun i j => if j = i then -∑ k ∈ univ.erase i, J i k else J i j) := by
  constructor
  · intro i j hij
    simpa only [ite_eq_right (Ne.symm hij)] using hJ i j
  · intro i
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hsum :
        ∑ j ∈ univ.erase i, (if j = i then -∑ k ∈ univ.erase i, J i k else J i j) =
          ∑ j ∈ univ.erase i, J i j := by
      exact sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)
    rw [hsum, ite_eq_left (rfl : i = i), neg_add_cancel]

private lemma occupation_bounds (a : Config 1) (x : Fin 2) :
    0 ≤ occ a x ∧ 0 ≤ 1 - occ a x := by
  unfold occ
  refine ⟨by positivity, sub_nonneg.mpr ?_⟩
  have hx := (a x).isLt
  exact_mod_cast (show (a x).val ≤ 1 by omega)

private lemma contact_nonneg (a : Config 1) (x : Fin 2) : 0 ≤ cpFlipRate 2 a x := by
  unfold cpFlipRate
  refine add_nonneg (occupation_bounds a x).1 (mul_nonneg
    (mul_nonneg (by norm_num) (occupation_bounds a x).2) (sum_nonneg fun y _ => ?_))
  split_ifs
  · exact (occupation_bounds a y).1
  · exact le_rfl

private lemma diffusion_nonneg (a : Config 1) (x y : Fin 2) :
    0 ≤ (3 : ℝ) * (occ a x * (1 - occ a y)) :=
  mul_nonneg (by norm_num) (mul_nonneg (occupation_bounds a x).1 (occupation_bounds a y).2)

private lemma open_rate_matrix : IsRateMatrix (dcpRateMatrix 1 2 3 4 5 6 7) := by
  classical
  unfold dcpRateMatrix
  apply rate_matrix_of_jumps
  intro a a'
  unfold dcpJumpRate
  refine add_nonneg (add_nonneg (sum_nonneg fun x _ => ?_) ?_) ?_
  · by_cases h : a' = flip a x
    · rw [ite_eq_left h]
      refine add_nonneg (add_nonneg (contact_nonneg a x) ?_) ?_
      · split_ifs
        · exact add_nonneg (mul_nonneg (by norm_num) (occupation_bounds a 0).2)
            (mul_nonneg (by norm_num) (occupation_bounds a 0).1)
        · exact le_rfl
      · split_ifs
        · exact add_nonneg (mul_nonneg (by norm_num) (occupation_bounds a (Fin.last 1)).2)
            (mul_nonneg (by norm_num) (occupation_bounds a (Fin.last 1)).1)
        · exact le_rfl
    · simp [h]
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      · exact diffusion_nonneg a x y
      · exact le_rfl
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      · exact diffusion_nonneg a y x
      · exact le_rfl

private lemma marker_rate_matrix : IsRateMatrix (dualMarkerRateMatrix 1 2 3 4 5 6 7) := by
  classical
  unfold dualMarkerRateMatrix
  apply rate_matrix_of_jumps
  intro s s'
  unfold dualMarkerJumpRate
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun x _ => ?_) ?_) ?_) ?_) ?_
  · split_ifs
    · exact contact_nonneg s.1 x
    · exact le_rfl
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      · exact diffusion_nonneg s.1 x y
      · exact le_rfl
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      · exact diffusion_nonneg s.1 y x
      · exact le_rfl
  · split_ifs
    · exact mul_nonneg (by norm_num) (occupation_bounds s.1 0).1
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (by norm_num) (occupation_bounds s.1 (Fin.last 1)).1
    · exact le_rfl

private def leftInfected : Config 1 := fun x => if x = 0 then 1 else 0

private def rightParticle : DualConfig 1 := (2, fun x => if x = Fin.last 1 then 1 else 0, 1)

private def emptyBulk : DualConfig 1 := (2, fun _ => 0, 3)

example :
    dcpGen 2 3 4 5 6 7 (fun a => dualityFun 4 5 6 7 a rightParticle) leftInfected =
      dualGen 2 3 4 5 6 7 (dualityFun 4 5 6 7 leftInfected) rightParticle := by
  exact (dcp_duality 1 2 3 4 5 6 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) open_rate_matrix marker_rate_matrix).1 _ _

example :
    (∫ ω, dualityFun 4 5 6 7 (ctmcPath (dcpRateMatrix 1 2 3 4 5 6 7) leftInfected ω 1)
      rightParticle ∂ctmcInputMeasure open_rate_matrix) =
      ∫ ω, dualityFun 4 5 6 7 leftInfected
        (dualPath 1 (dualMarkerRateMatrix 1 2 3 4 5 6 7) rightParticle ω 1)
        ∂ctmcInputMeasure marker_rate_matrix := by
  exact (dcp_duality 1 2 3 4 5 6 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) open_rate_matrix marker_rate_matrix).2.1 1 _ _

example : ∃! π : Config 1 → ℝ,
    IsDcpStationaryLaw 1 (dcpRateMatrix 1 2 3 4 5 6 7) π ∧
    ∀ a b, Tendsto (fun t : ℝ≥0 => ctmcTransition (dcpRateMatrix 1 2 3 4 5 6 7) (t : ℝ) a b)
      atTop (𝓝 (π b)) := by
  exact (dcp_duality 1 2 3 4 5 6 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) open_rate_matrix marker_rate_matrix).2.2.1

example : ∃ a : Config 1, a ≠ (fun _ => 0) ∧
    0 < dcpRateMatrix 1 2 3 4 5 6 7 (fun _ => 0) a := by
  exact (dcp_duality 1 2 3 4 5 6 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) open_rate_matrix marker_rate_matrix).2.2.2.1 _

example : dualRateMatrix 1 2 3 4 5 6 7 emptyBulk rightParticle = 0 := by
  exact (dcp_duality 1 2 3 4 5 6 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) open_rate_matrix marker_rate_matrix).2.2.2.2.1 _
      (fun _ => rfl) _ (by decide)

private def EventuallyEmpty : Prop :=
  ∀ ξ : DualConfig 1, ∀ᵐ ω ∂ctmcInputMeasure marker_rate_matrix, ∀ᶠ t : ℝ≥0 in atTop,
    ∀ x, (dualPath 1 (dualMarkerRateMatrix 1 2 3 4 5 6 7) ξ ω t).2.1 x = 0

private def StationaryCorrelations : Prop :=
  ∀ π : Config 1 → ℝ, IsDcpStationaryLaw 1 (dcpRateMatrix 1 2 3 4 5 6 7) π →
    ∀ A : Finset (Fin 2),
      ENNReal.ofReal (∑ η ∈ univ.filter (fun η => ∀ x ∈ A, η x = 0), π η) =
        ∫⁻ ω, ENNReal.ofReal (5 / (4 + 5)) ^
            (dualLeftLimit 1 (dualMarkerRateMatrix 1 2 3 4 5 6 7) (dualStartConfig 1 A) ω).toReal *
          ENNReal.ofReal (6 / (6 + 7)) ^
            (dualRightLimit 1 (dualMarkerRateMatrix 1 2 3 4 5 6 7) (dualStartConfig 1 A) ω).toReal
          ∂ctmcInputMeasure marker_rate_matrix

example : ¬∃! π : DualConfig 1 → ℝ,
    IsDualStationaryLaw 1 (dualRateMatrix 1 2 3 4 5 6 7) π ∧
      EventuallyEmpty ∧ StationaryCorrelations := by
  exact (dcp_duality 1 2 3 4 5 6 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) open_rate_matrix marker_rate_matrix).2.2.2.2.2

end DomainsTest.Biology.Epidemiology.DiffusiveContactProcessDuality
