/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.Analysis.LaplaceTransform.CausalConvolution

/-! # Regression tests for the Laplace transform of a causal convolution -/

open MeasureTheory Set MetaMathlibExt ContinuousLinearMap
open scoped Matrix.Norms.Elementwise

private noncomputable def step {E : Type*} [Zero E] (c : E) : ℝ → E :=
  (Ici 0).indicator (fun _ ↦ c)

-- The sample at t = 1 violates the bound with M = 1, but does not affect any integral.
private noncomputable def spikedExp : ℝ → ℂ :=
  Function.update ((Ici 0).indicator (fun t : ℝ ↦ Complex.exp (-(t : ℂ)))) 1 7

private noncomputable def scalarMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (lsmul ℂ ℂ (E := ℂ)).bilinearRestrictScalars ℝ ℝ

private theorem spikedExp_eq {t : ℝ} (ht : 0 ≤ t) (h1 : t ≠ 1) :
    spikedExp t = Complex.exp (-(t : ℂ)) := by
  simp [spikedExp, Function.update_of_ne h1, ht]

-- Direct integration in time: for t > 0 the convolution is 1 - exp(-t), not a step or ramp.
-- In particular the integrand at the exceptional input time is ignored, even at an endpoint.
private theorem scalar_convolution_pos {t : ℝ} (ht : 0 < t) :
    posConvolution spikedExp (step (1 : ℂ)) scalarMul volume t = 1 - Complex.exp (-(t : ℂ)) := by
  simp only [posConvolution, indicator_of_mem (mem_Ioi.mpr ht)]
  calc
    _ = ∫ u in 0..t, Complex.exp (-(1 : ℂ) * (u : ℂ)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne (1 : ℝ)] with u hu hmem
      rw [uIoc_of_le ht.le] at hmem
      simp [scalarMul, spikedExp_eq hmem.1.le hu, step, sub_nonneg.mpr hmem.2, smul_eq_mul]
    _ = _ := by
      rw [integral_exp_mul_complex (by norm_num : -(1 : ℂ) ≠ 0)]
      simp
      ring

-- Both the negative-time branch and the zero-length interval give zero.
example : posConvolution spikedExp (step (1 : ℂ)) scalarMul volume (-1) = 0 := by
  simp [posConvolution]

example : posConvolution spikedExp (step (1 : ℂ)) scalarMul volume 0 = 0 := by
  simp [posConvolution]

private noncomputable def damp (r : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (r * (t : ℂ)) * f t

private theorem damp_spikedExp :
    damp (-2) spikedExp =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ ↦ Complex.exp (-(3 : ℂ) * (t : ℂ))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_mono Measure.restrict_le_self ((volume : Measure ℝ).ae_ne (1 : ℝ))] with t ht h1
  rw [damp, spikedExp_eq (mem_Ioi.mp ht).le h1, ← Complex.exp_add]
  congr 1
  ring

private theorem damp_step :
    damp (-2) (step (1 : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ ↦ Complex.exp (-(2 : ℂ) * (t : ℂ))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [damp, step, (mem_Ioi.mp ht).le]

private theorem damp_scalar_convolution :
    damp (-2) (posConvolution spikedExp (step (1 : ℂ)) scalarMul volume) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ ↦ Complex.exp (-(2 : ℂ) * (t : ℂ)) - Complex.exp (-(3 : ℂ) * (t : ℂ))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [damp, scalar_convolution_pos ht, mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  ring

-- At s = 2 the input integrals are 1/3 and 1/2, and the output integral is 1/2 - 1/3 = 1/6.
-- Check convergence and each value directly, without invoking the convolution theorem.
example :
    IntegrableOn (damp (-2) spikedExp) (Ioi 0) ∧
    IntegrableOn (damp (-2) (step (1 : ℂ))) (Ioi 0) ∧
    IntegrableOn (damp (-2) (posConvolution spikedExp (step (1 : ℂ)) scalarMul volume)) (Ioi 0) ∧
    (∫ t in Ioi 0, damp (-2) spikedExp t) = 1 / 3 ∧
    (∫ t in Ioi 0, damp (-2) (step (1 : ℂ)) t) = 1 / 2 ∧
    (∫ t in Ioi 0, damp (-2) (posConvolution spikedExp (step (1 : ℂ)) scalarMul volume) t) = 1 / 6 := by
  have h2 : (-(2 : ℂ)).re < 0 := by norm_num
  have h3 : (-(3 : ℂ)).re < 0 := by norm_num
  have i2 := integrableOn_exp_mul_complex_Ioi h2 0
  have i3 := integrableOn_exp_mul_complex_Ioi h3 0
  have v2 : (∫ t : ℝ in Ioi 0, Complex.exp (-(2 : ℂ) * (t : ℂ))) = 1 / 2 := by
    rw [integral_exp_mul_complex_Ioi h2]
    simp
  have v3 : (∫ t : ℝ in Ioi 0, Complex.exp (-(3 : ℂ) * (t : ℂ))) = 1 / 3 := by
    rw [integral_exp_mul_complex_Ioi h3]
    simp
  refine ⟨i3.congr damp_spikedExp.symm, i2.congr damp_step.symm,
    (i2.sub i3).congr damp_scalar_convolution.symm,
    (integral_congr_ae damp_spikedExp).trans v3, (integral_congr_ae damp_step).trans v2, ?_⟩
  rw [integral_congr_ae damp_scalar_convolution, integral_sub i2 i3, v2, v3]
  norm_num

-- Client: an exceptional point inside the positive ray need not meet the growth bound.
example : LaplaceConvergent spikedExp 2 ∧ LaplaceConvergent (step (1 : ℂ)) 2 ∧
    HasLaplace (posConvolution spikedExp (step (1 : ℂ)) scalarMul volume) 2
      (laplace spikedExp 2 * laplace (step (1 : ℂ)) 2) := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) := by fun_prop
  have hloc : LocallyIntegrable spikedExp volume := by
    refine (hcont.locallyIntegrable.indicator (measurableSet_Ici (a := (0 : ℝ)))).congr ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (1 : ℝ)] with t ht
    exact (Function.update_of_ne ht _ _).symm
  have hstep : LocallyIntegrable (step (1 : ℂ)) volume :=
    continuous_const.locallyIntegrable.indicator measurableSet_Ici
  have hbound : ∀ᵐ t ∂volume.restrict (Ici 0),
      ‖spikedExp t‖ ≤ 1 * Real.exp (0 * t) ∧ ‖step (1 : ℂ) t‖ ≤ 1 * Real.exp (0 * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_mono Measure.restrict_le_self ((volume : Measure ℝ).ae_ne (1 : ℝ))] with t ht h1
    rw [spikedExp_eq ht h1, Complex.norm_exp]
    simp [step, mem_Ici.mp ht]
  simpa only [scalarMul, lsmul_apply, smul_eq_mul] using
    hasLaplace_posConvolution (lsmul ℂ ℂ) hloc hstep
      (fun t ht ↦ by simp [spikedExp, Function.update_of_ne (by linarith : t ≠ 1), not_le.mpr ht])
      (fun t ht ↦ indicator_of_notMem (notMem_Ici.mpr ht) _) zero_le_one hbound
      (show (0 : ℝ) < (2 : ℂ).re by norm_num)

private noncomputable def matVec : Matrix (Fin 2) (Fin 1) ℂ →L[ℂ]
    (Fin 1 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)

private noncomputable def column : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.replicateCol (Fin 1) ![2, -3]

-- The column (2, -3) acts on the one-entry vector (4). On [0,2] the integrand is
-- (8, -12), so the forward convolution at t = 2 is (16, -24), in the output space ℂ².
example :
    posConvolution (step column) (step (fun _ : Fin 1 ↦ (4 : ℂ)))
      (matVec.bilinearRestrictScalars ℝ ℝ) volume 2 = ![16, -24] := by
  have h0 : (0 : ℝ) ≤ 2 := by norm_num
  delta posConvolution
  rw [indicator_of_mem (show (2 : ℝ) ∈ Ioi 0 by norm_num)]
  calc
    _ = ∫ _ in (0 : ℝ)..2, (![8, -12] : Fin 2 → ℂ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le h0
      intro u hu
      have hsub : (0 : ℝ) ≤ 2 - u := sub_nonneg.mpr hu.2.le
      simp only [step, indicator_of_mem (mem_Ici.mpr hu.1.le),
        indicator_of_mem (mem_Ici.mpr hsub)]
      change column.mulVec (fun _ : Fin 1 ↦ (4 : ℂ)) = _
      ext i
      fin_cases i <;> norm_num [column, Matrix.mulVec, dotProduct]
    _ = _ := by
      rw [intervalIntegral.integral_const]
      ext i
      fin_cases i <;> norm_num [← Complex.coe_smul, smul_eq_mul]

-- Client: the output transform is a two-entry vector, not a scalar or a matrix.
example :
    let v := step (fun _ : Fin 1 ↦ (4 : ℂ))
    HasLaplace (posConvolution (step column) v (matVec.bilinearRestrictScalars ℝ ℝ)) 2
      ((laplace (step column) 2).mulVec (laplace v 2)) := by
  intro v
  have hcol : ‖column‖ ≤ 4 := by
    apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 4)).2
    intro i j
    fin_cases i <;> norm_num [column]
  have hv : ‖(fun _ : Fin 1 ↦ (4 : ℂ))‖ ≤ 4 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).2 (fun _ ↦ by norm_num)
  refine (hasLaplace_posConvolution matVec (a := 0) (M := 4)
    (continuous_const.locallyIntegrable.indicator measurableSet_Ici)
    (continuous_const.locallyIntegrable.indicator measurableSet_Ici)
    (fun t ht ↦ indicator_of_notMem (notMem_Ici.mpr ht) _)
    (fun t ht ↦ indicator_of_notMem (notMem_Ici.mpr ht) _)
    (by norm_num) ?_ (show (0 : ℝ) < (2 : ℂ).re by norm_num)).2.2
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simpa only [v, step, indicator_of_mem ht, zero_mul, Real.exp_zero, mul_one] using ⟨hcol, hv⟩
