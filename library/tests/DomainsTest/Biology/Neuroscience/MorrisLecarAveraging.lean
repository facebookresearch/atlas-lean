/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.MorrisLecarAveraging

namespace WantedExt.Biology.MorrisLecarAveragingWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal ProbabilityTheory Topology

private def drift : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4; -2, -3]

private lemma focus_inverse :
    (focusBasis drift 1 2)⁻¹ = !![-(1 / 2), -(1 / 2); 0, -(1 / 2)] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [drift, focusBasis, Matrix.mul_apply, Fin.sum_univ_two]

example :
    (focusBasis drift 1 2).det = 4 ∧
      (focusBasis drift 1 2)⁻¹ * drift * focusBasis drift 1 2 = !![-1, 2; -2, -1] := by
  constructor
  · norm_num [drift, focusBasis, Matrix.det_fin_two]
  · rw [focus_inverse]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [drift, focusBasis, Matrix.mul_apply, Fin.sum_univ_two]

private lemma transformed_covariance : transformedCovariance drift 1 2 2 = !![1, 1; 1, 1] := by
  have hG : (gatingNoise 2)ᵀ = gatingNoise 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hInvT : (!![-(1 / 2), -(1 / 2); 0, -(1 / 2)] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      !![-(1 / 2), 0; -(1 / 2), -(1 / 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold transformedCovariance
  rw [focus_inverse, hG, hInvT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gatingNoise, Matrix.mul_apply, Fin.sum_univ_two]

example :
    0 < averagingScale drift 1 2 2 ∧
      averagingScale drift 1 2 2 ^ 2 = (transformedCovariance drift 1 2 2).trace / 2 ∧
      averagingScale drift 1 2 2 ^ 2 = -(2 ^ 2 * drift 0 1) / (2 * 2 ^ 2 * drift 1 0) := by
  rw [averagingScale, transformed_covariance]
  norm_num [Matrix.trace_fin_two, drift]

private lemma rotation_quarter_turn :
    rotationMatrix (Real.pi / 2) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.val_planeConformalMatrix]

example :
    rotationMatrix (-(Real.pi / 2)) * rotationMatrix (Real.pi / 2) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [rotation_quarter_turn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.val_planeConformalMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_neg, Real.sin_neg]

private def frequency (n : ℕ) : ℝ := (n : ℝ) + 2

private noncomputable def drifts (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (4 + frequency n ^ 2) / 2; -2, -3]

example
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Ω' : Type*) [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (x : Plane) (X : (n : ℕ) → ℝ≥0 → Ω n → Plane)
    (hXContinuous : ∀ n, ∀ᵐ a ∂P n, Continuous (fun t ↦ X n t a))
    (hXGaussian : ∀ n, IsGaussianProcess (X n) (P n))
    (hXInitial : ∀ n, ∀ᵐ a ∂P n,
      X n 0 a = (averagingScale (drifts n) 1 (frequency n) 2 / Real.sqrt 1) •
        (focusBasis (drifts n) 1 (frequency n)).toEuclideanLin x)
    (hXMean : ∀ n (t : ℝ≥0) (i : Fin 2),
      (∫ a, X n t a i ∂P n) =
        ((NormedSpace.exp ((t : ℝ) • drifts n)).toEuclideanLin
          ((averagingScale (drifts n) 1 (frequency n) 2 / Real.sqrt 1) •
            (focusBasis (drifts n) 1 (frequency n)).toEuclideanLin x)) i)
    (hXCovariance : ∀ n (s t : ℝ≥0) (i j : Fin 2),
      cov[fun a ↦ X n s a i, fun a ↦ X n t a j; P n] =
        linearCovariance (drifts n) (gatingNoise 2) s t i j)
    (T : ℝ) (hT : 0 ≤ T)
    (U : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, Plane))
    (hUMeasurable : ∀ n, AEMeasurable (U n) (P n))
    (hU : ∀ n, ∀ᵐ a ∂P n, ∀ t : Set.Icc (0 : ℝ) T,
      U n a t = (Real.sqrt 1 / averagingScale (drifts n) 1 (frequency n) 2) •
        (rotationMatrix (frequency n * (t : ℝ) / 1) *
          (focusBasis (drifts n) 1 (frequency n))⁻¹).toEuclideanLin
            (X n ((t : ℝ) / 1).toNNReal a))
    (S : Ω' → C(Set.Icc (0 : ℝ) T, Plane))
    (hSMeasurable : AEMeasurable S P')
    (hSGaussian : IsGaussianProcess (fun t a ↦ S a t) P')
    (hSInitial : ∀ᵐ a ∂P', S a ⟨0, le_rfl, hT⟩ = x)
    (hSMean : ∀ (t : Set.Icc (0 : ℝ) T) (i : Fin 2),
      (∫ a, S a t i ∂P') = Real.exp (-(t : ℝ)) * x i)
    (hSCovariance : ∀ (s t : Set.Icc (0 : ℝ) T) (i j : Fin 2),
      cov[fun a ↦ S a s i, fun a ↦ S a t j; P'] =
        if i = j then
          (Real.exp (-|(t : ℝ) - (s : ℝ)|) - Real.exp (-((s : ℝ) + (t : ℝ)))) / 2
        else 0)
    (t : Set.Icc (0 : ℝ) T) :
    (focusBasis drift 1 2).det ≠ 0 ∧
      (focusBasis drift 1 2)⁻¹ * drift * focusBasis drift 1 2 = !![-1, 2; -2, -1] ∧
      0 < averagingScale drift 1 2 2 ∧
      averagingScale drift 1 2 2 ^ 2 = (transformedCovariance drift 1 2 2).trace / 2 ∧
      averagingScale drift 1 2 2 ^ 2 = -(2 ^ 2 * drift 0 1) / (2 * 2 ^ 2 * drift 1 0) ∧
      (∀ n, ∀ᵐ a ∂P n, U n a ⟨0, le_rfl, hT⟩ = x) ∧
      TendstoInDistribution (fun n a ↦ U n a t) atTop (fun a ↦ S a t) P P' ∧
      (∀ n, ∀ᵐ a ∂P n, X n (t : ℝ).toNNReal a =
        (averagingScale (drifts n) 1 (frequency n) 2 / Real.sqrt 1) •
          (focusBasis (drifts n) 1 (frequency n) *
            rotationMatrix (-frequency n * (t : ℝ))).toEuclideanLin (U n a t)) := by
  have hTrace (n : ℕ) : (drifts n).trace = -2 * 1 := by
    norm_num [drifts, Matrix.trace_fin_two]
  have hDet (n : ℕ) : (drifts n).det = 1 ^ 2 + frequency n ^ 2 := by
    simp [drifts, Matrix.det_fin_two]
    ring
  have hFreq (n : ℕ) : 0 < frequency n := by unfold frequency; positivity
  have hRatio : Tendsto (fun n ↦ 1 / frequency n) atTop (𝓝 0) := by
    simpa only [one_div, frequency, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨hFocus, hInit, hConv, hRec⟩ := morris_lecar_ou_modulated_rotation
    Ω P Ω' P' drifts (fun _ ↦ 1) frequency (fun _ ↦ 2) (fun _ ↦ by norm_num)
    hFreq (fun _ ↦ by norm_num) hTrace hDet hRatio x X hXContinuous hXGaussian hXInitial
    hXMean hXCovariance T hT U hUMeasurable hU S hSMeasurable hSGaussian hSInitial hSMean
    hSCovariance
  have hBase : drifts 0 = drift := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [drifts, drift, frequency]
  have hF0 := hFocus 0
  rw [hBase, show frequency 0 = 2 by norm_num [frequency]] at hF0
  obtain ⟨hQ, hConj, hPos, hTraceScale, hScale⟩ := hF0
  refine ⟨hQ, hConj, hPos, hTraceScale, hScale, hInit,
    hConv.continuous_comp (continuous_eval_const t), ?_⟩
  intro n
  filter_upwards [hRec n] with a ha
  simpa only [div_one] using ha t

end WantedExt.Biology.MorrisLecarAveragingWanted
