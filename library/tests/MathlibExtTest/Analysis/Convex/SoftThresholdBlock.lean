/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SoftThresholdBlock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Examples of soft-threshold block optimization -/

noncomputable section

open SoftThresholdBlock WithLp NormedSpace Matrix Finset
open scoped InnerProductSpace

namespace SoftThresholdBlockTest

private abbrev pair (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![x, y]

private lemma pair_sq (x y : ℝ) : ‖pair x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma pair_mass (x y : ℝ) : mass (pair x y) = |x| + |y| := by
  simp [mass, Fin.sum_univ_two]

private lemma pair_ne {x y : ℝ} (hx : x ≠ 0) : pair x y ≠ 0 :=
  fun h => hx (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h)

private lemma active_residual : residual (pair 4 (-3)) 1 = pair 3 (-2) := by
  apply PiLp.ext; intro i; fin_cases i <;> norm_num [SoftThresholdBlock.residual, Real.sign]

private lemma active_norm : ‖pair 3 (-2)‖ = √13 := by
  rw [← Real.sqrt_sq (norm_nonneg _), pair_sq]; norm_num

-- An active positive threshold reaches the dual bound, not just the requested budget.
private theorem active_equality :
    let a := pair 4 (-3)
    let c := 5 / √13
    let z := normalize (residual a 1)
    z ∈ feasible c ∧ IsMaxOn (inner ℝ a) (feasible c) z ∧ ⟪a, z⟫_ℝ = √13 + c := by
  dsimp only
  have hm : mass (normalize (residual (pair 4 (-3)) 1)) = 5 / √13 := by
    rw [active_residual, NormedSpace.normalize, mass, Fin.sum_univ_two, active_norm]
    norm_num [pair, PiLp.smul_apply, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√13)⁻¹)]
    ring
  have ho := normalized_optimal (pair 4 (-3)) (by norm_num : (0 : ℝ) ≤ 1)
    (by rw [active_residual]; exact pair_ne (by norm_num)) hm.le (.inr hm)
  refine ⟨ho.1, ho.2, ?_⟩
  rw [active_residual, NormedSpace.normalize, real_inner_smul_right, active_norm,
    EuclideanSpace.inner_eq_star_dotProduct]
  norm_num [pair, dotProduct, Fin.sum_univ_two]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]

private def ties : EuclideanSpace ℝ (Fin 2) := pair 1 (-1)

private lemma ties_top : top ties = univ := by
  have h : ‖ties.ofLp‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by
    intro i; fin_cases i <;> norm_num [ties, pair, Real.norm_eq_abs]))
    (by simpa [ties, pair] using norm_le_pi_norm ties.ofLp 0)
  ext i
  simp only [top, mem_filter, mem_univ, true_and, iff_true, h]
  fin_cases i <;> norm_num [ties, pair]

private theorem small_signed_tie : block ties 1 = pair (1 / 2) (-1 / 2) := by
  have hn : ties ≠ 0 := pair_ne (by norm_num)
  have h₂ : ‖ties‖ < 2 := by
    have h := pair_sq 1 (-1); change ‖ties‖ ^ 2 = _ at h; nlinarith
  have hl : ¬ mass ties / ‖ties‖ ≤ 1 := by
    rw [not_le, lt_div_iff₀ (norm_pos_iff.mpr hn), one_mul]
    have hm : mass ties = 2 := by norm_num [ties, pair_mass]
    rwa [hm]
  have hc : ¬ √((top ties).card : ℝ) ≤ 1 := by rw [ties_top]; norm_num
  simp only [block, dite_eq_right hn, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0),
    dite_eq_right hl, dite_eq_right hc]
  have hpeak (i : Fin 2) : |ties i| = ‖ties.ofLp‖ :=
    (mem_filter.mp (ties_top ▸ mem_univ i : i ∈ top ties)).2
  rw [tiedBlock, ties_top]
  apply PiLp.ext; intro i
  simp only [PiLp.smul_apply, topSigns, ite_eq_left (hpeak i)]
  fin_cases i <;> norm_num [ties, pair, Real.sign]

-- Different thresholds have the same nonzero normalized residual on an all-top plateau.
private theorem tied_plateau :
    normalize (residual ties (1 / 2)) = normalize (residual ties 0) := by
  rw [residual_zero]
  have h : residual ties (1 / 2) = (1 / 2 : ℝ) • ties := by
    apply PiLp.ext; intro i; fin_cases i <;>
      norm_num [ties, pair, SoftThresholdBlock.residual, Real.sign, PiLp.smul_apply]
  rw [h, normalize_smul_of_pos (by norm_num)]

private theorem loose_budget : block (pair 0 (-2)) 2 = normalize (pair 0 (-2)) := by
  have hn : ‖pair 0 (-2)‖ = 2 := by
    have h := pair_sq 0 (-2); nlinarith [norm_nonneg (pair 0 (-2))]
  have hn' : pair 0 (-2) ≠ 0 := norm_pos_iff.mp (by rw [hn]; norm_num)
  norm_num [block, hn', pair_mass, hn]

private theorem empty_block (c : ℝ) : block (0 : EuclideanSpace ℝ (Fin 0)) c = 0 := by
  simp [block]

private theorem no_budget : block (pair 1 1) 0 = 0 := by simp [block]

private theorem zero_score_nonzero_competitor :
    IsMaxOn (inner ℝ (0 : EuclideanSpace ℝ (Fin 2))) (feasible 1) (pair 1 0) := by
  apply (zero_score ?_).2
  constructor
  · apply le_of_sq_le_sq _ zero_le_one; norm_num [pair_sq]
  · norm_num [pair_mass]

-- Dimensions differ: the transpose really takes the new left vector back to the right space.
private theorem rectangular_zero (u : EuclideanSpace ℝ (Fin 2)) :
    let X : Matrix (Fin 2) (Fin 3) ℝ := 0
    let v := block (toLp 2 (Xᵀ *ᵥ u.ofLp)) 1
    v = 0 ∧ block (toLp 2 (X *ᵥ v.ofLp)) 1 = 0 := by
  simp [block]

private theorem below_unit_budget :
    mass (tiedBlock ties (1 / 2)) = 1 / 2 ∧
      ⟪ties, tiedBlock ties (1 / 2)⟫_ℝ = ‖ties.ofLp‖ * (1 / 2) := by
  have hn : ties ≠ 0 := pair_ne (by norm_num)
  have h := tied_optimal hn (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by
    rw [ties_top]; norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])
  exact ⟨h.1, h.2.2.1⟩

private theorem endpoint_unit : ‖tiedBlock ties (√2)‖ = 1 := by
  have hn : ties ≠ 0 := pair_ne (by norm_num)
  have h := tied_optimal hn (Real.sqrt_nonneg 2) (by rw [ties_top]; norm_num)
  rw [h.2.1, ties_top]; norm_num

-- For this nonsymmetric matrix at the first left coordinate the next right score is the first
-- row, not the first column. The zero first column would give a different right score.
private theorem transpose_score :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]
    toLp 2 (Xᵀ *ᵥ (pair 1 0).ofLp) = pair 0 2 ∧
      toLp 2 (X *ᵥ (pair 1 0).ofLp) = (0 : EuclideanSpace ℝ (Fin 2)) := by
  dsimp only
  constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, pair]

end SoftThresholdBlockTest
