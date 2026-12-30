/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.OptimalNormRescaling
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Metric OptimalNormRescaling

private theorem comparison {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    ∃ m > 0, ∃ M > 0, ∀ x : E, m * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ M * ‖x‖ := by
  let m := ‖e.symm.toContinuousLinearMap‖ + 1
  let M := ‖e.toContinuousLinearMap‖ + 1
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨m⁻¹, inv_pos.mpr hm, M, by dsimp [M]; positivity, fun x => ?_⟩
  constructor
  · apply (inv_mul_le_iff₀ hm).mpr
    have h := e.symm.toContinuousLinearMap.le_opNorm (e x)
    change ‖e.symm (e x)‖ ≤ _ at h; rw [e.symm_apply_apply] at h
    dsimp [m]; linarith [norm_nonneg (e x)]
  · have h := e.toContinuousLinearMap.le_opNorm x
    change ‖e x‖ ≤ _ at h; dsimp [M]; linarith [norm_nonneg x]

-- Lebl II 8.2.13(a): the coefficient vector has the Euclidean norm, not the sup norm.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) :
    ∃ m > 0, ∃ M > 0, ∀ c : EuclideanSpace ℝ (Fin n),
      m * ‖c‖ ≤ ‖∑ i, c i • b i‖ ∧ ‖∑ i, c i • b i‖ ≤ M * ‖c‖ := by
  let coord := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let e := (coord.trans b.equivFun.symm).toContinuousLinearEquiv
  obtain ⟨m, hm, M, hM, h⟩ := comparison e
  refine ⟨m, hm, M, hM, fun c => ?_⟩
  have H := h c
  change m * ‖c‖ ≤ ‖b.equivFun.symm c.ofLp‖ ∧ ‖b.equivFun.symm c.ofLp‖ ≤ M * ‖c‖ at H
  simpa only [Module.Basis.equivFun_symm_apply] using H

-- Parts (b,c): transport either norm along a linear identification. This includes dimension zero.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗ[ℝ] F) :
    (∃ m > 0, ∃ M > 0, ∀ x : E, m * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ M * ‖x‖) ∧
      (∀ S : Set E, IsOpen (e '' S) ↔ IsOpen S) :=
  ⟨comparison e.toContinuousLinearEquiv,
    fun _ => e.toContinuousLinearEquiv.toHomeomorph.isOpen_image⟩

private noncomputable def stretch : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ((LinearEquiv.smulOfNeZero ℝ ℝ 3 (by norm_num)).prodCongr (.refl ℝ ℝ)).toContinuousLinearEquiv

private theorem norms : ‖stretch.toContinuousLinearMap‖ = 3 ∧
    ‖stretch.symm.toContinuousLinearMap‖ = 1 := by
  have e (x : ℝ × ℝ) : stretch x = (3 * x.1, x.2) := rfl
  have d (x : ℝ × ℝ) : stretch.symm x = ((3 : ℝ)⁻¹ * x.1, x.2) := rfl
  constructor
  · apply le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_))
    · have h := stretch.toContinuousLinearMap.le_opNorm ((1, 0) : ℝ × ℝ)
      change ‖stretch (1, 0)‖ ≤ _ at h; rw [e] at h; norm_num [Prod.norm_def] at h; exact h
    · change ‖stretch x‖ ≤ 3 * ‖x‖; rw [e]
      simp only [Prod.norm_def, norm_mul, Real.norm_ofNat, max_le_iff]
      constructor <;> linarith [le_max_left ‖x.1‖ ‖x.2‖, le_max_right ‖x.1‖ ‖x.2‖, norm_nonneg x.2]
  · apply le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_))
    · have h := stretch.symm.toContinuousLinearMap.le_opNorm ((0, 1) : ℝ × ℝ)
      change ‖stretch.symm (0, 1)‖ ≤ _ at h; rw [d] at h; norm_num [Prod.norm_def] at h; exact h
    · change ‖stretch.symm x‖ ≤ 1 * ‖x‖; rw [d]
      simp only [Prod.norm_def, norm_mul, norm_inv, Real.norm_ofNat, one_mul, max_le_iff]
      constructor <;> linarith [le_max_left ‖x.1‖ ‖x.2‖, le_max_right ‖x.1‖ ‖x.2‖, norm_nonneg x.1]

-- For the diagonal stretch (3x,y), the attained extremes are 1 and 3. The least possible
-- relative error is 1/2, and the single positive scale achieving it is 1/2.
example : let S := (fun x => ‖stretch x‖) '' sphere 0 1
    IsLeast S 1 ∧ IsGreatest S 3 ∧
    IsLeast {δ : ℝ | ∃ a > 0, ∀ x, |a * ‖stretch x‖ - ‖x‖| ≤ δ * ‖x‖} (1/2) ∧
      ∀ a > 0, (∀ x, |a * ‖stretch x‖ - ‖x‖| ≤ (1/2) * ‖x‖) ↔ a = 1/2 := by
  have ext := attained_stretches stretch
  have opt := minimax_rescaling stretch
  dsimp only at ext opt ⊢; rw [norms.1, norms.2] at ext opt
  norm_num only [inv_one] at ext opt
  exact ⟨ext.1, ext.2, opt⟩

-- The endpoint inequalities work in both directions, even when tested at a nonoptimal scale.
example : (∀ x, |2 * ‖stretch x‖ - ‖x‖| ≤ 5 * ‖x‖) ∧
    ¬ ∀ x, |2 * ‖stretch x‖ - ‖x‖| ≤ 4 * ‖x‖ := by
  rw [relative_error_iff stretch (by norm_num), relative_error_iff stretch (by norm_num)]
  norm_num [norms.1, norms.2]
