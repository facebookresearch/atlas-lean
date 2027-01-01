/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.ContactSet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity

/-! # Tests for the Hessian estimate for the sigma-2 equation in dimension four -/

open MathlibExt.Analysis.HessianEstimatesWanted.HessianEstimates
open MathlibExt.Analysis.PDE.SigmaTwo.Internal
open Laplacian Metric MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace Topology

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ### Multiples of the identity -/

private lemma isSymmetric_smul_id (a : ℝ) :
    ((a • ContinuousLinearMap.id ℝ ℝ⁴ : ℝ⁴ →L[ℝ] ℝ⁴) : ℝ⁴ →ₗ[ℝ] ℝ⁴).IsSymmetric := fun v w => by
  simp [real_inner_smul_left, real_inner_smul_right]

-- The four eigenvalues of `a • id` are equal to `a`, and there are six pairs of them.
private lemma sigma_two_smul_id (a : ℝ) :
    σ₂ (a • ContinuousLinearMap.id ℝ ℝ⁴) = 6 * a ^ 2 := by
  have hs := isSymmetric_smul_id a
  have he : ∀ i, hs.eigenvalues rfl i = a := fun i => by
    have h1 : a • hs.eigenvectorBasis rfl i
        = hs.eigenvalues rfl i • hs.eigenvectorBasis rfl i := hs.apply_eigenvectorBasis rfl i
    have h2 : hs.eigenvectorBasis rfl i ≠ 0 := (hs.eigenvectorBasis rfl).toBasis.ne_zero i
    exact (smul_left_injective ℝ h2 h1).symm
  rw [σ₂, dite_eq_left hs]
  simp only [he]
  rw [finrank_euclideanSpace_fin, Fin.sum_univ_four]
  simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  norm_num
  ring

private lemma frobeniusNorm_smul_id {a : ℝ} (ha : 0 ≤ a) :
    frobeniusNorm (a • ContinuousLinearMap.id ℝ ℝ⁴) = 2 * a := by
  have h1 : (((a • ContinuousLinearMap.id ℝ ℝ⁴ : ℝ⁴ →L[ℝ] ℝ⁴)).toLinearMap.adjoint ∘ₗ
      (a • ContinuousLinearMap.id ℝ ℝ⁴ : ℝ⁴ →L[ℝ] ℝ⁴)).trace ℝ ℝ⁴ = (2 * a) ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 4) ℝ), Fin.sum_univ_four]
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    simp [norm_smul]
    ring
  rw [frobeniusNorm, h1, Real.sqrt_sq (by positivity)]

-- By convention `σ₂` is `0` on an operator which is not symmetric.
example (T : ℝ⁴ →L[ℝ] ℝ⁴) (hT : ¬ (T : ℝ⁴ →ₗ[ℝ] ℝ⁴).IsSymmetric) : σ₂ T = 0 := by
  rw [σ₂, dite_eq_right hT]

/-! ### A quadratic solution -/

private noncomputable def parab (a : ℝ) (x : ℝ⁴) : ℝ := a / 2 * ‖x‖ ^ 2

private lemma fderiv_parab (a : ℝ) : fderiv ℝ (parab a) = fun x => a • innerSL ℝ x := by
  funext x
  change fderiv ℝ (fun x : ℝ⁴ => a / 2 * ‖x‖ ^ 2) x = _
  rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a / 2)).fderiv]
  ext v
  simp
  ring

private lemma fderiv_fderiv_parab (a : ℝ) (x : ℝ⁴) :
    fderiv ℝ (fderiv ℝ (parab a)) x = a • innerSL ℝ := by
  rw [fderiv_parab]
  exact ((innerSL ℝ).hasFDerivAt.const_smul a).fderiv

private lemma H_parab (a : ℝ) {x : ℝ⁴} (hx : x ∈ ball (0 : ℝ⁴) 1) :
    H (parab a) (ball 0 1) x = a • ContinuousLinearMap.id ℝ ℝ⁴ := by
  have hU : IsOpen (ball (0 : ℝ⁴) 1) := isOpen_ball
  have h1 : fderivWithin ℝ (fderivWithin ℝ (parab a) (ball 0 1)) (ball 0 1) x = a • innerSL ℝ := by
    rw [fderivWithin_of_isOpen hU hx, ← fderiv_fderiv_parab a x]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU.mem_nhds hx] with y hy using fderivWithin_of_isOpen hU hy
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [H, InnerProductSpace.continuousLinearMapOfBilin_apply, h1]
  simp [real_inner_smul_left]

private lemma laplacian_parab (a : ℝ) (x : ℝ⁴) : Δ (parab a) x = 4 * a := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have h1 : ∀ i, (a • innerSL ℝ : ℝ⁴ →L[ℝ] ℝ⁴ →L[ℝ] ℝ) (e i) (e i) = a := fun i => by
    change a * ⟪e i, e i⟫ = a
    rw [real_inner_self_eq_norm_sq, e.norm_eq_one]
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, fderiv_fderiv_parab, Matrix.cons_val_zero,
    Matrix.cons_val_one, h1]
  simp

private lemma contDiff_parab (a : ℝ) : ContDiff ℝ ∞ (parab a) :=
  contDiff_const.mul (contDiff_id.norm_sq ℝ)

private lemma eC1NormOn_parab_lt_top (a : ℝ) :
    eC1NormOn (parab a) (ball (0 : ℝ⁴) 1) < (∞ : ℝ≥0∞) := by
  have h1 : ∀ᵐ x ∂(volume.restrict (ball (0 : ℝ⁴) 1)), ‖x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine memLp_top_of_bound (contDiff_parab a).continuous.aestronglyMeasurable |a / 2| ?_
    filter_upwards [h1] with x hx
    rw [parab, norm_mul, Real.norm_eq_abs, norm_pow, norm_norm]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  · rw [fderiv_parab]
    have hc : Continuous fun x : ℝ⁴ => a • innerSL ℝ x := by fun_prop
    refine memLp_top_of_bound hc.aestronglyMeasurable |a| ?_
    filter_upwards [h1] with x hx
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    exact mul_le_of_le_one_right (abs_nonneg _) hx

-- The hypotheses of the theorem are satisfied by `x ↦ |x|² / (2 √6)`, whose Hessian is
-- `(1 / √6) • id`; its Frobenius norm `2 / √6` is bounded by the constant of the theorem.
example : ∃ C : ℝ≥0∞ → ℝ, 2 * (√6)⁻¹ ≤ C (eC1NormOn (parab (√6)⁻¹) (ball (0 : ℝ⁴) 1)) := by
  obtain ⟨C, hC⟩ := theorem_1_1
  have h6 : 0 < (√6 : ℝ)⁻¹ := by positivity
  have h := hC (parab (√6)⁻¹) (contDiff_parab _).contDiffOn (eC1NormOn_parab_lt_top _)
    (fun x _ => by rw [laplacian_parab]; positivity)
    (fun x hx => by
      rw [H_parab _ hx, sigma_two_smul_id, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num)
  rw [H_parab _ (mem_ball_self one_pos), frobeniusNorm_smul_id h6.le] at h
  exact ⟨C, h⟩

-- The sign condition on the Laplacian is not redundant: the opposite function solves the same
-- equation with a negative Laplacian.
example (x : ℝ⁴) (hx : x ∈ ball (0 : ℝ⁴) 1) :
    σ₂ (H (parab (-(√6)⁻¹)) (ball 0 1) x) = 1 ∧ Δ (parab (-(√6)⁻¹)) x < 0 := by
  have h6 : 0 < (√6 : ℝ)⁻¹ := by positivity
  refine ⟨?_, by rw [laplacian_parab]; linarith⟩
  rw [H_parab _ hx, sigma_two_smul_id, neg_sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

-- The `C¹` norm of a constant function is its absolute value.
example (c : ℝ) : eC1NormOn (fun _ : ℝ⁴ => c) (ball (0 : ℝ⁴) 1) = ‖c‖ₑ := by
  have h1 : volume.restrict (ball (0 : ℝ⁴) 1) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos _ _ one_pos).ne'
  have h2 : fderiv ℝ (fun _ : ℝ⁴ => c) = fun _ => 0 := by
    funext x
    exact fderiv_const_apply c
  rw [eC1NormOn, h2, eLpNorm_const _ ENNReal.top_ne_zero h1,
    eLpNorm_const _ ENNReal.top_ne_zero h1, ← ofReal_norm (0 : ℝ⁴ →L[ℝ] ℝ), norm_zero]
  simp

/-! ### Auxiliary notions of the proof -/

-- The directional derivative of a linear form is its value.
example (L : ℝ⁴ →L[ℝ] ℝ) (v x : ℝ⁴) : pd v L x = L v := by
  simp [pd]

-- Four equal eigenvalues `1 / √6` have second elementary symmetric function `1`.
example : HessianEigenvalues (fun _ => (√6)⁻¹) (4 * (√6)⁻¹) where
  tr := by simp
  pos := by positivity
  eqn := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
    norm_num

-- A horizontal graph is touched from above at every point by paraboloids opening upwards, and at
-- no point by paraboloids opening downwards.
example : touchAbove 0 1 = closedBall (0 : ℝ⁴) (1 / 4) := by
  refine Set.Subset.antisymm touchAbove_subset fun x hx => ⟨hx, fun z _ => ?_⟩
  simp [quadPoly]

example : touchAbove 0 (-1) = (∅ : Set ℝ⁴) := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h2 : ‖EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ)‖ = 1 / 2 := by simp
  have key : ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2), z = x := fun z hz => by
    have h3 := hx.2 z hz
    simp only [quadPoly, Pi.zero_apply, fderiv_zero, zero_apply, zero_div, add_zero, zero_add] at h3
    have h4 : ‖z - x‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm h4 (sq_nonneg _))))
  have h5 := key 0 (by simp)
  have h6 := key (EuclideanSpace.single 0 (1 / 2)) (by
    rw [mem_closedBall_zero_iff, h2])
  rw [← h5] at h6
  rw [h6, norm_zero] at h2
  norm_num at h2
