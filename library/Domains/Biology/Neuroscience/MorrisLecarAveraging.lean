/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Complex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# OU-modulated rotation at a Morris–Lecar stable focus

The main result is `morris_lecar_ou_modulated_rotation`.
-/

@[expose] public section

namespace WantedExt.Biology.MorrisLecarAveragingWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ProbabilityTheory Matrix Matrix.Norms.Frobenius

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The source's change of coordinates at a stable focus: the matrix
`!![-ω, M 0 0 + lam; 0, M 1 0]`, with rows `(-ω, m₁₁ + λ)` and `(0, m₂₁)`. -/
def focusBasis (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-ω, M 0 0 + lam; 0, M 1 0]

/-- The diffusion matrix `!![0, 0; 0, σ]`: noise of amplitude `σ` acting only on the second
(potassium gating) coordinate. -/
def gatingNoise (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, σ]

/-- Positive-angle rotation, using Mathlib's conformal matrix. -/
noncomputable def rotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.planeConformalMatrix (Real.cos θ) (Real.sin θ)
    (by rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero)

/-- The covariance `Q⁻¹ * G * Gᵀ * (Q⁻¹)ᵀ` of the diffusion after the source's change of
coordinates, where `Q = focusBasis M lam ω` and `G = gatingNoise σ`. -/
noncomputable def transformedCovariance (M : Matrix (Fin 2) (Fin 2) ℝ)
    (lam ω σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (focusBasis M lam ω)⁻¹ * gatingNoise σ * (gatingNoise σ)ᵀ *
    ((focusBasis M lam ω)⁻¹)ᵀ

/-- The averaging scale `√(trace B / 2)` (the nonnegative real square root), where
`B = transformedCovariance M lam ω σ`. -/
noncomputable def averagingScale (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ : ℝ) : ℝ :=
  Real.sqrt ((transformedCovariance M lam ω σ).trace / 2)

/-- Covariance kernel of the continuous Gaussian solution of `dX = M X dt + G dB`
from a deterministic initial state. -/
noncomputable def linearCovariance (M G : Matrix (Fin 2) (Fin 2) ℝ)
    (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ u in (0 : ℝ)..min s t,
    NormedSpace.exp ((s - u) • M) * G * Gᵀ *
      (NormedSpace.exp ((t - u) • M))ᵀ

section Helpers

private lemma focus_identities (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ : ℝ)
    (hω : 0 < ω) (hσ : 0 < σ) (hTrace : M.trace = -2 * lam)
    (hDet : M.det = lam ^ 2 + ω ^ 2) :
    (focusBasis M lam ω).det ≠ 0 ∧
      (focusBasis M lam ω)⁻¹ * M * focusBasis M lam ω = !![-lam, ω; -ω, -lam] ∧
      0 < averagingScale M lam ω σ ∧
      averagingScale M lam ω σ ^ 2 = (transformedCovariance M lam ω σ).trace / 2 ∧
      averagingScale M lam ω σ ^ 2 = -(σ ^ 2 * M 0 1) / (2 * ω ^ 2 * M 1 0) := by
  have hd : M 1 1 = -2 * lam - M 0 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two, eq_sub_iff_add_eq, add_comm] using hTrace
  have hbc : M 0 1 * M 1 0 = -((M 0 0 + lam) ^ 2 + ω ^ 2) := by
    rw [Matrix.det_fin_two, hd] at hDet
    nlinarith only [hDet]
  have hc : M 1 0 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hbc
    nlinarith [sq_pos_of_pos hω, sq_nonneg (M 0 0 + lam)]
  have hQ : (focusBasis M lam ω).det ≠ 0 := by
    simpa [focusBasis, Matrix.det_fin_two] using mul_ne_zero (neg_ne_zero.mpr hω.ne') hc
  have hconj : M * focusBasis M lam ω =
      focusBasis M lam ω * !![-lam, ω; -ω, -lam] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [focusBasis, Matrix.mul_apply, Fin.sum_univ_two, hd] <;>
      nlinarith only [hbc]
  have hInv : (focusBasis M lam ω)⁻¹ =
      !![-1 / ω, (M 0 0 + lam) / (ω * M 1 0); 0, 1 / M 1 0] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [focusBasis, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
    ring
  have hB : (transformedCovariance M lam ω σ).trace =
      ((M 0 0 + lam) / (ω * M 1 0) * σ) ^ 2 + (1 / M 1 0 * σ) ^ 2 := by
    unfold transformedCovariance
    rw [show (focusBasis M lam ω)⁻¹ * gatingNoise σ * (gatingNoise σ)ᵀ *
        ((focusBasis M lam ω)⁻¹)ᵀ =
        ((focusBasis M lam ω)⁻¹ * gatingNoise σ) *
          ((focusBasis M lam ω)⁻¹ * gatingNoise σ)ᵀ by
      rw [Matrix.transpose_mul, mul_assoc]]
    simp [hInv, gatingNoise, Matrix.trace, Fin.sum_univ_two, pow_two]
    rfl
  have hpos : 0 < (transformedCovariance M lam ω σ).trace / 2 := by
    rw [hB]
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero (one_div_ne_zero hc) hσ.ne'))) (by norm_num)
  refine ⟨hQ, ?_, Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le, ?_⟩
  · rw [mul_assoc, hconj, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ),
      one_mul]
  · rw [averagingScale, Real.sq_sqrt hpos.le, hB]
    field_simp
    linear_combination hbc

private lemma rotation_zero : rotationMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.val_planeConformalMatrix]

private lemma rotation_neg_mul (θ : ℝ) : rotationMatrix (-θ) * rotationMatrix θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.val_planeConformalMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_neg, Real.sin_neg] <;>
    nlinarith only [Real.cos_sq_add_sin_sq θ]

private lemma rotation_add (a b : ℝ) :
    rotationMatrix a * rotationMatrix b = rotationMatrix (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.val_planeConformalMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sin_add, Real.cos_add] <;> ring

private lemma euclidean_mul_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  change ((A * B) *ᵥ (fun j ↦ v j)) i = (A *ᵥ (B *ᵥ (fun j ↦ v j))) i
  rw [Matrix.mulVec_mulVec]

private lemma euclidean_one_apply (v : Plane) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by
  ext i
  change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun j ↦ v j)) i = v i
  rw [Matrix.one_mulVec]

private lemma damped_rotation_exp (lam ω r : ℝ) :
    NormedSpace.exp (r • (!![-lam, ω; -ω, -lam] : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (-(lam * r)) • rotationMatrix (-(ω * r)) := by
  let z : ℂ := ⟨-(lam * r), -(ω * r)⟩
  let L := Algebra.leftMulMatrix Complex.basisOneI
  have hL : Continuous L :=
    L.toLinearMap.continuous_of_finiteDimensional
  have hmat : L z = r • (!![-lam, ω; -ω, -lam] : Matrix (Fin 2) (Fin 2) ℝ) := by
    change Algebra.leftMulMatrix Complex.basisOneI z = _
    rw [Algebra.leftMulMatrix_complex]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z] <;> ring
  have hexp : NormedSpace.exp (L z) = L (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.map_exp L hL z).symm
  rw [← hmat, hexp]
  change Algebra.leftMulMatrix Complex.basisOneI (Complex.exp z) = _
  rw [Algebra.leftMulMatrix_complex]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z, Complex.exp_re, Complex.exp_im, rotationMatrix, Matrix.val_planeConformalMatrix]

private lemma exp_in_focus_basis (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω r : ℝ)
    (hQ : (focusBasis M lam ω).det ≠ 0)
    (hconj : (focusBasis M lam ω)⁻¹ * M * focusBasis M lam ω = !![-lam, ω; -ω, -lam]) :
    (focusBasis M lam ω)⁻¹ * NormedSpace.exp (r • M) * focusBasis M lam ω =
      Real.exp (-(lam * r)) • rotationMatrix (-(ω * r)) := by
  have hUnit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQ)
  rw [← Matrix.exp_conj' _ _ hUnit, Matrix.mul_smul, Matrix.smul_mul, hconj, damped_rotation_exp]

private lemma rotating_propagator (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω s u : ℝ)
    (hQ : (focusBasis M lam ω).det ≠ 0)
    (hconj : (focusBasis M lam ω)⁻¹ * M * focusBasis M lam ω = !![-lam, ω; -ω, -lam]) :
    (rotationMatrix (ω * s) * (focusBasis M lam ω)⁻¹) * NormedSpace.exp ((s - u) • M) =
      Real.exp (-(lam * (s - u))) • (rotationMatrix (ω * u) * (focusBasis M lam ω)⁻¹) := by
  have hUnit := isUnit_iff_ne_zero.mpr hQ
  let Q := focusBasis M lam ω
  let E := NormedSpace.exp ((s - u) • M)
  calc
    (rotationMatrix (ω * s) * Q⁻¹) * E =
        rotationMatrix (ω * s) * ((Q⁻¹ * E * Q) * Q⁻¹) := by
      rw [mul_assoc, mul_assoc (Q⁻¹ * E), Matrix.mul_nonsing_inv _ hUnit, mul_one]
    _ = _ := by
      dsimp only [Q, E]
      rw [exp_in_focus_basis _ _ _ _ hQ hconj, Matrix.smul_mul, Matrix.mul_smul,
        ← mul_assoc, rotation_add, show ω * s + -(ω * (s - u)) = ω * u by ring]

private lemma covariance_eq_of_ae_eq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f f' g g' : A → ℝ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    cov[f, g; μ] = cov[f', g'; μ] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  apply integral_congr_ae
  filter_upwards [hf, hg] with a hfa hga
  rw [hfa, hga]

private lemma covariance_euclidean_map {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {f g : A → Plane}
    (hf : HasGaussianLaw f μ) (hg : HasGaussianLaw g μ)
    (L R B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ k l, cov[fun a ↦ f a k, fun a ↦ g a l; μ] = B k l) (i j : Fin 2) :
    cov[fun a ↦ (L.toEuclideanLin (f a)) i, fun a ↦ (R.toEuclideanLin (g a)) j; μ] =
      (L * B * Rᵀ) i j := by
  change cov[fun a ↦ ∑ k, L i k * f a k, fun a ↦ ∑ l, R j l * g a l; μ] = _
  have hL (k : Fin 2) : MemLp (fun a ↦ L i k * f a k) 2 μ :=
    ((hf.map_fun (EuclideanSpace.proj k)).memLp_two).const_mul _
  have hR (l : Fin 2) : MemLp (fun a ↦ R j l * g a l) 2 μ :=
    ((hg.map_fun (EuclideanSpace.proj l)).memLp_two).const_mul _
  rw [covariance_fun_sum_fun_sum hL hR]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hB, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two]
  ring

private lemma rotating_covariance (M G : Matrix (Fin 2) (Fin 2) ℝ)
    (lam ω s t c : ℝ) (hQ : (focusBasis M lam ω).det ≠ 0)
    (hconj : (focusBasis M lam ω)⁻¹ * M * focusBasis M lam ω = !![-lam, ω; -ω, -lam]) :
    c • ((rotationMatrix (ω * s) * (focusBasis M lam ω)⁻¹) *
      linearCovariance M G s t * (rotationMatrix (ω * t) * (focusBasis M lam ω)⁻¹)ᵀ) =
      ∫ u in (0 : ℝ)..min s t,
        (c * Real.exp (-(lam * (s - u))) * Real.exp (-(lam * (t - u)))) •
          ((rotationMatrix (ω * u) * (focusBasis M lam ω)⁻¹ * G) *
            (rotationMatrix (ω * u) * (focusBasis M lam ω)⁻¹ * G)ᵀ) := by
  let Q := focusBasis M lam ω
  let A := rotationMatrix (ω * s) * Q⁻¹
  let B := rotationMatrix (ω * t) * Q⁻¹
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun E := c • (A * E * Bᵀ)
      map_add' E F := by simp [mul_add, add_mul, smul_add]
      map_smul' r E := by simp [smul_comm c r] }
  let F (u : ℝ) := NormedSpace.exp ((s - u) • M) * G * Gᵀ *
    (NormedSpace.exp ((t - u) • M))ᵀ
  change L.toContinuousLinearMap (∫ u in (0 : ℝ)..min s t, F u) = _
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  refine (L.toContinuousLinearMap.intervalIntegral_comp_comm
    (hF.intervalIntegrable (μ := volume) 0 (min s t))).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro u _
  change c • (A * F u * Bᵀ) = _
  have hp (r : ℝ) :=
    rotating_propagator M lam ω r u hQ hconj
  calc
    c • (A * F u * Bᵀ) =
        c • ((A * NormedSpace.exp ((s - u) • M) * G) *
          (B * NormedSpace.exp ((t - u) • M) * G)ᵀ) := by
      simp only [F, Matrix.transpose_mul, mul_assoc]
    _ = _ := by
      dsimp only [A, B, Q]
      rw [hp s, hp t]
      simp only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul]
      congr 1
      ring

private noncomputable def rotatedNoise (M G : Matrix (Fin 2) (Fin 2) ℝ)
    (lam ω θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotationMatrix θ * (focusBasis M lam ω)⁻¹ * G

private lemma rescaled_rotating_covariance (M G : Matrix (Fin 2) (Fin 2) ℝ)
    (lam ω τ s t : ℝ) (hlam : 0 < lam) (hQ : (focusBasis M lam ω).det ≠ 0)
    (hconj : (focusBasis M lam ω)⁻¹ * M * focusBasis M lam ω = !![-lam, ω; -ω, -lam]) :
    (Real.sqrt lam / τ) ^ 2 • ((rotationMatrix (ω * s / lam) * (focusBasis M lam ω)⁻¹) *
      linearCovariance M G (s / lam) (t / lam) *
      (rotationMatrix (ω * t / lam) * (focusBasis M lam ω)⁻¹)ᵀ) =
      Real.exp (-(s + t)) • (∫ u in (0 : ℝ)..min s t, (Real.exp (2 * u) / τ ^ 2) •
        (rotatedNoise M G lam ω (ω / lam * u) * (rotatedNoise M G lam ω (ω / lam * u))ᵀ)) := by
  let F (u : ℝ) := (Real.exp (-(s + t)) * (Real.exp (2 * u) / τ ^ 2)) •
    (rotatedNoise M G lam ω (ω / lam * u) * (rotatedNoise M G lam ω (ω / lam * u))ᵀ)
  calc
    _ = lam • (∫ u in (0 : ℝ)..min (s / lam) (t / lam), F (u * lam)) := by
      simp only [mul_div_assoc ω]
      rw [rotating_covariance _ _ _ _ _ _ _ hQ hconj, ← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro u _
      have hs : lam * (s / lam - u) = s - u * lam := by field_simp
      have ht : lam * (t / lam - u) = t - u * lam := by field_simp
      have harg : ω / lam * (u * lam) = ω * u := by field_simp
      dsimp only [F, rotatedNoise]
      rw [hs, ht, harg, smul_smul, div_pow, Real.sq_sqrt hlam.le]
      congr 1
      rw [show -(s - u * lam) = -s + u * lam by ring,
        show -(t - u * lam) = -t + u * lam by ring,
        neg_add, two_mul, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    _ = ∫ u in (0 : ℝ)..min s t, F u := by
      rw [intervalIntegral.smul_integral_comp_mul_right, zero_mul,
        min_div_div_right hlam.le]
      congr 2
      field_simp
    _ = _ := by
      rw [← intervalIntegral.integral_smul]
      simp only [F, smul_smul]

private noncomputable def normalizedNoise (M : Matrix (Fin 2) (Fin 2) ℝ)
    (lam ω σ : ℝ) : ℂ :=
  let D := (focusBasis M lam ω)⁻¹ * gatingNoise σ
  let τ := averagingScale M lam ω σ
  ⟨D 0 1 / τ, D 1 1 / τ⟩

private lemma noise_zero_column (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ θ : ℝ) (i : Fin 2) :
    rotatedNoise M (gatingNoise σ) lam ω θ i 0 = 0 := by
  unfold rotatedNoise
  simp [Matrix.mul_apply, Fin.sum_univ_two, gatingNoise]

private lemma normalizedNoise_normSq (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ : ℝ)
    (hτ : 0 < averagingScale M lam ω σ)
    (hTrace : averagingScale M lam ω σ ^ 2 = (transformedCovariance M lam ω σ).trace / 2) :
    Complex.normSq (normalizedNoise M lam ω σ) = 2 := by
  let D := (focusBasis M lam ω)⁻¹ * gatingNoise σ
  let τ := averagingScale M lam ω σ
  have hD (i : Fin 2) : D i 0 = 0 := by
    simpa [rotatedNoise, rotation_zero] using noise_zero_column M lam ω σ 0 i
  have hB : transformedCovariance M lam ω σ = D * Dᵀ := by
    simp only [transformedCovariance, D, Matrix.transpose_mul, mul_assoc]
  rw [hB, Matrix.trace_fin_two] at hTrace
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hD, zero_mul,
    zero_add] at hTrace
  rw [Complex.normSq_apply]
  change D 0 1 / τ * (D 0 1 / τ) + D 1 1 / τ * (D 1 1 / τ) = 2
  field_simp [show τ ≠ 0 from hτ.ne']
  linarith only [hTrace]

private noncomputable def harmonicEntry (i j : Fin 2) : ℂ →L[ℝ] ℝ :=
  if i = j then (if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) • Complex.reCLM
  else (1 / 2 : ℝ) • Complex.imCLM

private lemma noise_entry (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ θ : ℝ)
    (hN : Complex.normSq (normalizedNoise M lam ω σ) = 2) (i j : Fin 2) :
    let D := rotatedNoise M (gatingNoise σ) lam ω θ
    (D * Dᵀ) i j / averagingScale M lam ω σ ^ 2 =
      (if i = j then 1 else 0) +
        harmonicEntry i j ((normalizedNoise M lam ω σ) ^ 2 *
          Complex.exp (⟨0, 2 * θ⟩ : ℂ)) := by
  let D := rotatedNoise M (gatingNoise σ) lam ω θ
  let τ := averagingScale M lam ω σ
  let z := normalizedNoise M lam ω σ
  let ei : ℂ := ⟨0, θ⟩
  let w := Complex.exp ei * z
  have hsq : w ^ 2 = z ^ 2 * Complex.exp (⟨0, 2 * θ⟩ : ℂ) := by
    dsimp only [w]
    rw [mul_pow, mul_comm, pow_two (Complex.exp ei), ← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp [ei, two_mul]
  have hw : Complex.normSq w = 2 := by
    rw [Complex.normSq_mul, hN, Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp [ei]
  have hD0 (k : Fin 2) : D k 0 = 0 := noise_zero_column M lam ω σ θ k
  have hD1 : D 0 1 / τ = w.re ∧ D 1 1 / τ = w.im := by
    dsimp only [w, z, τ, D, ei, normalizedNoise, rotatedNoise]
    rw [mul_assoc]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rotationMatrix, Matrix.val_planeConformalMatrix,
      Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, gatingNoise]
    constructor <;> ring
  dsimp only
  rw [← hsq]
  change (D * Dᵀ) i j / τ ^ 2 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hD0, zero_mul, zero_add,
    pow_two τ, mul_div_mul_comm]
  rw [Complex.normSq_apply] at hw
  fin_cases i <;> fin_cases j <;>
    simp [harmonicEntry, pow_two, Complex.mul_re, Complex.mul_im, hD1.1, hD1.2] <;>
    linarith only [hw]

private lemma oscillatory_noise_integral (z : ℂ) (hN : Complex.normSq z = 2)
    (k m : ℝ) (hk : 0 < k) :
    ‖∫ u in (0 : ℝ)..m, z ^ 2 * Complex.exp ((⟨2, k⟩ : ℂ) * u)‖ ≤
      (2 * (Real.exp (2 * m) + 1)) / k := by
  let c : ℂ := ⟨2, k⟩
  have hc : c ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [c] at h
  have hden : k ≤ ‖c‖ := by
    simpa [c, abs_of_pos hk] using Complex.abs_im_le_norm c
  have hz : ‖z ^ 2‖ = 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, hN]
  change ‖∫ u in (0 : ℝ)..m, z ^ 2 * Complex.exp (c * u)‖ ≤ _
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, norm_mul, hz, norm_div]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  calc
    2 * (‖Complex.exp (c * (m : ℂ)) - 1‖ / ‖c‖) ≤
        2 * ((‖Complex.exp (c * (m : ℂ))‖ + ‖(1 : ℂ)‖) / k) := by
      gcongr
      exact norm_sub_le _ _
    _ = _ := by
      rw [Complex.norm_exp, norm_one, ← mul_div_assoc]
      simp [c, Complex.mul_re]

private lemma exp_integral (b : ℝ) :
    (∫ u in (0 : ℝ)..b, Real.exp (2 * u)) = (Real.exp (2 * b) - 1) / 2 := by
  simpa only [mul_comm (2 : ℝ), zero_mul, Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using
    (intervalIntegral.integral_comp_mul_right
      (f := Real.exp) (a := 0) (b := b) (by norm_num : (2 : ℝ) ≠ 0)).trans
        (congrArg ((2 : ℝ)⁻¹ • ·) integral_exp)

private lemma integrated_noise_entry (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ m : ℝ)
    (hN : Complex.normSq (normalizedNoise M lam ω σ) = 2) (i j : Fin 2) :
    let τ := averagingScale M lam ω σ
    let k := 2 * (ω / lam)
    (∫ u in (0 : ℝ)..m,
      (Real.exp (2 * u) / τ ^ 2) *
        (rotatedNoise M (gatingNoise σ) lam ω (ω / lam * u) *
          (rotatedNoise M (gatingNoise σ) lam ω (ω / lam * u))ᵀ) i j) =
      (if i = j then (Real.exp (2 * m) - 1) / 2 else 0) +
        harmonicEntry i j (∫ u in (0 : ℝ)..m,
          (normalizedNoise M lam ω σ) ^ 2 * Complex.exp ((⟨2, k⟩ : ℂ) * u)) := by
  let z := normalizedNoise M lam ω σ
  let k := 2 * (ω / lam)
  let D (u : ℝ) := rotatedNoise M (gatingNoise σ) lam ω (ω / lam * u)
  let f (u : ℝ) := z ^ 2 * Complex.exp ((⟨2, k⟩ : ℂ) * u)
  let g (u : ℝ) := (if i = j then 1 else 0) * Real.exp (2 * u)
  let L := harmonicEntry i j
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  change (∫ u in (0 : ℝ)..m, Real.exp (2 * u) / averagingScale M lam ω σ ^ 2 *
    (D u * (D u)ᵀ) i j) = _ + L (∫ u in (0 : ℝ)..m, f u)
  calc
    _ = ∫ u in (0 : ℝ)..m, g u + L (f u) := by
      apply intervalIntegral.integral_congr
      intro u _
      change Real.exp (2 * u) / averagingScale M lam ω σ ^ 2 * (D u * (D u)ᵀ) i j =
        g u + L (f u)
      rw [div_mul_eq_mul_div, mul_div_assoc, noise_entry M lam ω σ _ hN i j]
      have he : ((⟨2, k⟩ : ℂ) * u) = (↑(2 * u) : ℂ) + ⟨0, 2 * (ω / lam * u)⟩ := by
        apply Complex.ext
        · simp [Complex.mul_re]
        · simp [k, Complex.mul_im]
          ring
      have hF : f u = Real.exp (2 * u) •
          (z ^ 2 * Complex.exp (⟨0, 2 * (ω / lam * u)⟩ : ℂ)) := by
        dsimp only [f]
        rw [he, Complex.exp_add, ← Complex.ofReal_exp, Complex.real_smul]
        ring
      rw [hF, map_smul]
      change _ = g u + Real.exp (2 * u) * _
      dsimp only [g, z, L]
      ring
    _ = _ := by
      have hLf : Continuous (fun u ↦ L (f u)) := L.continuous.comp hf
      rw [intervalIntegral.integral_add (hg.intervalIntegrable (μ := volume) 0 m)
        (hLf.intervalIntegrable (μ := volume) 0 m)]
      congr 1
      · by_cases hij : i = j
        · simp only [g, hij, ite_true, one_mul]
          exact exp_integral m
        · simp [g, hij]
      · exact L.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) 0 m)

private lemma ou_covariance_diagonal (s t : ℝ) :
    Real.exp (-(s + t)) * ((Real.exp (2 * min s t) - 1) / 2) =
      (Real.exp (-|t - s|) - Real.exp (-(s + t))) / 2 := by
  have h : -(s + t) + 2 * min s t = -|t - s| := by
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst)]
      ring
    · rw [min_eq_right hts, abs_of_nonpos (sub_nonpos.mpr hts)]
      ring
  rw [← mul_div_assoc, mul_sub, ← Real.exp_add, h, mul_one]

private lemma gaussian_weighted_memLp {J B : Type*} [MeasurableSpace B] {ν : Measure B}
    {Y : B → EuclideanSpace ℝ J} [Finite J] (hY : HasGaussianLaw Y ν) (w : ℝ) (i : J) :
    MemLp (fun a ↦ Y a i * w) 2 ν := by
  classical
  let _ := Fintype.ofFinite J
  exact (hY.map_fun (EuclideanSpace.proj i)).memLp_two.mul_const _

open scoped RealInnerProductSpace in
private lemma gaussian_inner_mean {J B : Type*} [Fintype J] [MeasurableSpace B] {ν : Measure B}
    [IsProbabilityMeasure ν] {Y : B → EuclideanSpace ℝ J}
    (hY : HasGaussianLaw Y ν) (w : EuclideanSpace ℝ J) :
    (∫ a, ⟪w, Y a⟫ ∂ν) = ∑ i, (∫ a, Y a i ∂ν) * w i := by
  have hInner (v : EuclideanSpace ℝ J) : ⟪w, v⟫ = ∑ i, v i * w i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp_rw [hInner]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
  · exact fun i _ ↦ (gaussian_weighted_memLp hY (w i) i).integrable (by norm_num)

open scoped RealInnerProductSpace in
private lemma gaussian_inner_variance {J B : Type*} [Fintype J] [MeasurableSpace B] {ν : Measure B}
    [IsProbabilityMeasure ν] {Y : B → EuclideanSpace ℝ J}
    (hY : HasGaussianLaw Y ν) (w : EuclideanSpace ℝ J) :
    Var[fun a ↦ ⟪w, Y a⟫; ν] =
      ∑ i, ∑ j, (cov[fun a ↦ Y a i, fun a ↦ Y a j; ν] * w j) * w i := by
  have hm : AEMeasurable (fun a ↦ ⟪w, Y a⟫) ν :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable hY.aemeasurable
  rw [← covariance_self hm]
  have hInner (v : EuclideanSpace ℝ J) : ⟪w, v⟫ = ∑ i, v i * w i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp_rw [hInner]
  rw [covariance_fun_sum_fun_sum (fun i ↦ gaussian_weighted_memLp hY (w i) i)
    (fun i ↦ gaussian_weighted_memLp hY (w i) i)]
  simp_rw [covariance_mul_const_left, covariance_mul_const_right]

open scoped RealInnerProductSpace in
private lemma gaussian_vectors_converge {J : Type*} [Finite J]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {V : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {W : A → EuclideanSpace ℝ J}
    (hV : ∀ n, HasGaussianLaw (V n) (P n)) (hW : HasGaussianLaw W μ)
    (hMean : ∀ j : J, Tendsto (fun n ↦ ∫ a, V n a j ∂P n) atTop (𝓝 (∫ a, W a j ∂μ)))
    (hCov : ∀ i j : J,
      Tendsto (fun n ↦ cov[fun a ↦ V n a i, fun a ↦ V n a j; P n]) atTop
        (𝓝 cov[fun a ↦ W a i, fun a ↦ W a j; μ])) :
    TendstoInDistribution V atTop W P μ := by
  classical
  let _ := Fintype.ofFinite J
  apply TendstoInDistribution.of_tendsto_charFun (fun n ↦ (hV n).aemeasurable) hW.aemeasurable
  intro w
  simp only [(hV _).charFun_map_eq, hW.charFun_map_eq]
  have hm :
      Tendsto (fun n ↦ ∫ a, ⟪w, V n a⟫ ∂P n) atTop (𝓝 (∫ a, ⟪w, W a⟫ ∂μ)) := by
    simp_rw [gaussian_inner_mean (hV _) w, gaussian_inner_mean hW w]
    exact tendsto_finsetSum _ (fun i _ ↦ (hMean i).mul_const (w i))
  have hv :
      Tendsto (fun n ↦ Var[fun a ↦ ⟪w, V n a⟫; P n]) atTop
        (𝓝 Var[fun a ↦ ⟪w, W a⟫; μ]) := by
    simp_rw [gaussian_inner_variance (hV _) w, gaussian_inner_variance hW w]
    exact tendsto_finsetSum _ (fun i _ ↦ tendsto_finsetSum _ (fun j _ ↦
      ((hCov i j).mul_const (w j)).mul_const (w i)))
  have hmC := (Complex.continuous_ofReal.tendsto _).comp hm
  have hvC := (Complex.continuous_ofReal.tendsto _).comp hv
  exact (Complex.continuous_exp.tendsto _).comp ((hmC.mul_const Complex.I).sub (hvC.div_const 2))

private lemma gaussian_process_finite_evaluations {J : Type*}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {V : (n : ℕ) → J → Ω n → Plane} {W : J → A → Plane}
    (hV : ∀ n, IsGaussianProcess (V n) (P n)) (hW : IsGaussianProcess W μ)
    (hMean : ∀ t i, Tendsto (fun n ↦ ∫ a, V n t a i ∂P n) atTop (𝓝 (∫ a, W t a i ∂μ)))
    (hCov : ∀ s t i j,
      Tendsto (fun n ↦ cov[fun a ↦ V n s a i, fun a ↦ V n t a j; P n]) atTop
        (𝓝 cov[fun a ↦ W s a i, fun a ↦ W t a j; μ])) (I : Finset J) :
    TendstoInDistribution (fun n a ↦ I.restrict (fun t ↦ V n t a)) atTop
      (fun a ↦ I.restrict (fun t ↦ W t a)) P μ := by
  let L : (I → Plane) →ₗ[ℝ] EuclideanSpace ℝ (I × Fin 2) :=
    { toFun v := WithLp.toLp 2 (fun k ↦ v k.1 k.2)
      map_add' v w := by ext k; rfl
      map_smul' c v := by ext k; rfl }
  let K : EuclideanSpace ℝ (I × Fin 2) →ₗ[ℝ] (I → Plane) :=
    { toFun v t := WithLp.toLp 2 (fun i ↦ v (t, i))
      map_add' v w := by ext t i; rfl
      map_smul' c v := by ext t i; rfl }
  have h := gaussian_vectors_converge
    (fun n ↦ ((hV n).hasGaussianLaw I).map_fun L.toContinuousLinearMap)
    ((hW.hasGaussianLaw I).map_fun L.toContinuousLinearMap)
    (fun k ↦ hMean k.1 k.2) (fun k l ↦ hCov k.1 l.1 k.2 l.2)
  exact h.continuous_comp K.toContinuousLinearMap.continuous

section PathLaws

open Set

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private lemma probabilityMeasure_pi_ext_of_finset_eval
    {ι : Type*} (μ ν : ProbabilityMeasure (ι → E))
    (h : ∀ I : Finset ι, μ.map I.restrict = ν.map I.restrict) :
    μ = ν := by
  let P := fun I : Finset ι =>
    ((μ.map I.restrict : ProbabilityMeasure (I → E)) : Measure (I → E))
  let _ (I : Finset ι) : IsProbabilityMeasure (P I) := by
    dsimp [P]
    infer_instance
  have hμ : IsProjectiveLimit (μ : Measure (ι → E)) P := by
    intro I
    rfl
  have hν : IsProjectiveLimit (ν : Measure (ι → E)) P := by
    intro I
    exact congrArg ProbabilityMeasure.toMeasure (h I).symm
  exact ProbabilityMeasure.toMeasure_injective (hμ.unique hν)

private lemma probabilityMeasure_map_map {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω''] (μ : ProbabilityMeasure Ω)
    {f : Ω → Ω'} {g : Ω' → Ω''} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

private lemma continuousPath_measure_ext_of_finset_eval (T : ℝ)
    (μ ν : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E))
    (h : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      μ.map (fun f => I.restrict (fun t => f t)) =
        ν.map (fun f => I.restrict (fun t => f t))) :
    μ = ν := by
  classical
  obtain ⟨s, hs_countable, hs_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) T)
  let _ : Countable s := hs_countable
  let e := fun f : C(Set.Icc (0 : ℝ) T, E) => fun t : s => f t
  have he : Continuous e :=
    continuous_pi fun t => continuous_eval_const (t : Set.Icc (0 : ℝ) T)
  have he_injective : Function.Injective e := by
    intro f g hfg
    apply ContinuousMap.coe_injective
    apply hs_dense.denseRange_val.equalizer f.continuous g.continuous
    simpa only [e, Function.comp_def] using hfg
  have he_embedding : MeasurableEmbedding e :=
    he.measurableEmbedding he_injective
  have hmap : μ.map e = ν.map e := by
    apply probabilityMeasure_pi_ext_of_finset_eval
    intro J
    let I := J.image fun t : s => (t : Set.Icc (0 : ℝ) T)
    have hdj (j : J) : (j : Set.Icc (0 : ℝ) T) ∈ I :=
      Finset.mem_image.2 ⟨j, j.2, rfl⟩
    let eI := fun f : C(Set.Icc (0 : ℝ) T, E) =>
      I.restrict (fun t => f t)
    let eJ := fun f : C(Set.Icc (0 : ℝ) T, E) =>
      J.restrict (fun j => f (j : Set.Icc (0 : ℝ) T))
    let r := fun x : I → E => fun j : J =>
      x ⟨(j : Set.Icc (0 : ℝ) T), hdj j⟩
    have heI : Measurable eI :=
      Measurable.of_eval fun t => ContinuousMap.measurable_eval
        (t : Set.Icc (0 : ℝ) T)
    have hr : Measurable r :=
      Measurable.of_eval fun j =>
        measurable_pi_apply
          (⟨(j : Set.Icc (0 : ℝ) T), hdj j⟩ : I)
    have hcomp : r ∘ eI = eJ := by
      funext f j
      rfl
    have hrestrict : J.restrict ∘ e = eJ := by
      funext f j
      rfl
    calc
      (μ.map e).map J.restrict = μ.map eJ := by
        rw [probabilityMeasure_map_map μ he.measurable J.measurable_restrict, hrestrict]
      _ = (μ.map eI).map r := by rw [probabilityMeasure_map_map μ heI hr, hcomp]
      _ = (ν.map eI).map r := congrArg (fun ρ => ρ.map r) (h I)
      _ = ν.map eJ := by rw [probabilityMeasure_map_map ν heI hr, hcomp]
      _ = (ν.map e).map J.restrict := by
        rw [probabilityMeasure_map_map ν he.measurable J.measurable_restrict, hrestrict]
  apply ProbabilityMeasure.toMeasure_injective
  apply he_embedding.map_injective
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg ProbabilityMeasure.toMeasure hmap

private lemma tendsto_continuousPath_of_tight_of_finset_eval (T : ℝ)
    (μs : ℕ → ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E))
    (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E))
    (htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E)) :
        Measure C(Set.Icc (0 : ℝ) T, E)) | ν ∈ Set.range μs})
    (hfdd : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      Tendsto
        (fun n => (μs n).map
          (fun f : C(Set.Icc (0 : ℝ) T, E) =>
            I.restrict (fun t => f t)))
        atTop
        (𝓝 (μ.map
          (fun f : C(Set.Icc (0 : ℝ) T, E) =>
            I.restrict (fun t => f t))))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  have hcompact : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet htight
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmem : ∀ n, μs (ns n) ∈ closure (Set.range μs) := fun n =>
    subset_closure (Set.mem_range_self (ns n))
  obtain ⟨ν, -, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hmem
  refine ⟨φ, ?_⟩
  have hnsφ : Tendsto (fun n => ns (φ n)) atTop atTop :=
    hns.comp hφ.tendsto_atTop
  have hν : ν = μ := by
    apply continuousPath_measure_ext_of_finset_eval T
    intro I
    let e := fun f : C(Set.Icc (0 : ℝ) T, E) =>
      I.restrict (fun t => f t)
    have he : Continuous e :=
      continuous_pi fun t => continuous_eval_const
        (t : Set.Icc (0 : ℝ) T)
    have hcluster : Tendsto
        (fun n => (μs (ns (φ n))).map e) atTop (𝓝 (ν.map e)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun n => μs (ns (φ n))) ν hconv he
    have hlimit : Tendsto
        (fun n => (μs (ns (φ n))).map e) atTop (𝓝 (μ.map e)) := by
      simpa only [e, Function.comp_def] using (hfdd I).comp hnsφ
    exact tendsto_nhds_unique hcluster hlimit
  simpa only [Function.comp_def, hν] using hconv


end PathLaws

private lemma gaussian_scalar_path_law_eq {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {T : ℝ} {V : A → C(Set.Icc (0 : ℝ) T, ℝ)} {W : B → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hVm : AEMeasurable V μ) (hWm : AEMeasurable W ν)
    (hV : IsGaussianProcess (fun t a ↦ V a t) μ)
    (hW : IsGaussianProcess (fun t a ↦ W a t) ν)
    (hMean : ∀ t, (∫ a, V a t ∂μ) = ∫ a, W a t ∂ν)
    (hCov : ∀ s t, cov[fun a ↦ V a s, fun a ↦ V a t; μ] =
      cov[fun a ↦ W a s, fun a ↦ W a t; ν]) :
    μ.map V = ν.map W := by
  let v : ProbabilityMeasure _ := ⟨μ.map V, inferInstance⟩
  let w : ProbabilityMeasure _ := ⟨ν.map W, inferInstance⟩
  change v.toMeasure = w.toMeasure
  congr 1
  apply continuousPath_measure_ext_of_finset_eval T
  intro I
  let L : (I → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ I := (WithLp.linearEquiv 2 ℝ _).symm
  let e (f : C(Set.Icc (0 : ℝ) T, ℝ)) := I.restrict (fun t ↦ f t)
  have h := gaussian_vectors_converge
    (Ω := fun _ ↦ A) (P := fun _ ↦ μ) (μ := ν)
    (fun _ ↦ (hV.hasGaussianLaw I).map_fun L.toLinearMap.toContinuousLinearMap)
    ((hW.hasGaussianLaw I).map_fun L.toLinearMap.toContinuousLinearMap)
    (fun k ↦ hMean k ▸ tendsto_const_nhds) (fun k l ↦ hCov k l ▸ tendsto_const_nhds)
  have h' : TendstoInDistribution (fun (_ : ℕ) a ↦ e (V a)) atTop (e ∘ W) (fun _ ↦ μ) ν :=
    h.continuous_comp L.symm.toLinearMap.toContinuousLinearMap.continuous
  have he : Measurable e :=
    Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval (t : Set.Icc (0 : ℝ) T)
  have hev : v.map e = ⟨μ.map (e ∘ V), inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact AEMeasurable.map_map_of_aemeasurable he.aemeasurable hVm
  have hew : w.map e = ⟨ν.map (e ∘ W), inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact AEMeasurable.map_map_of_aemeasurable he.aemeasurable hWm
  change v.map e = w.map e
  exact tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ v.map e) atTop (𝓝 (v.map e)))
    (by simpa only [hev, hew, Function.comp_def] using h'.tendsto)

private lemma integral_clock {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ f u ∧ f u ≤ 2 * Real.exp (2 * u)) :
    ∃ C : C(Set.Icc (0 : ℝ) T, Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1)),
      (∀ t, (C t : ℝ) = ∫ u in (0 : ℝ)..(t : ℝ), f u) ∧
      LipschitzWith (2 * Real.exp (2 * T)).toNNReal C ∧ Monotone C := by
  let G (t : Set.Icc (0 : ℝ) T) := ∫ u in (0 : ℝ)..(t : ℝ), f u
  have hG (t : Set.Icc (0 : ℝ) T) : G t ∈ Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1) := by
    have hs (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (t : ℝ)) : u ∈ Set.Icc (0 : ℝ) T :=
      ⟨hu.1, hu.2.trans t.property.2⟩
    refine ⟨intervalIntegral.integral_nonneg t.property.1 (fun u hu ↦ (hb u (hs u hu)).1), ?_⟩
    have hle := intervalIntegral.integral_mono_on t.property.1
      (hf.intervalIntegrable (μ := volume) 0 (t : ℝ))
      ((show Continuous (fun u : ℝ ↦ 2 * Real.exp (2 * u)) by fun_prop).intervalIntegrable
        (μ := volume) 0 (t : ℝ)) (fun u hu ↦ (hb u (hs u hu)).2)
    rw [intervalIntegral.integral_const_mul, exp_integral] at hle
    have ht : Real.exp (2 * (t : ℝ)) ≤ Real.exp (2 * T) := by
      gcongr
      exact t.property.2
    dsimp only [G]
    linarith
  have hd {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) :
      0 ≤ G t - G s ∧ G t - G s ≤ (2 * Real.exp (2 * T)) * ((t : ℝ) - (s : ℝ)) := by
    change (s : ℝ) ≤ (t : ℝ) at hst
    dsimp only [G]
    rw [intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable (μ := volume) 0 (t : ℝ))
      (hf.intervalIntegrable (μ := volume) 0 (s : ℝ))]
    have hs (u : ℝ) (hu : u ∈ Set.Icc (s : ℝ) (t : ℝ)) : u ∈ Set.Icc (0 : ℝ) T :=
      ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
    refine ⟨intervalIntegral.integral_nonneg hst (fun u hu ↦ (hb u (hs u hu)).1), ?_⟩
    have hle := intervalIntegral.integral_mono_on hst
      (hf.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ))
      (continuous_const.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ))
      (fun u hu ↦ (hb u (hs u hu)).2.trans (show 2 * Real.exp (2 * u) ≤ 2 * Real.exp (2 * T) by
        gcongr
        exact (hs u hu).2))
    calc
      _ ≤ ∫ _ in (s : ℝ)..(t : ℝ), 2 * Real.exp (2 * T) := hle
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hm : Monotone G := fun _ _ hst ↦ sub_nonneg.mp (hd hst).1
  let g (t : Set.Icc (0 : ℝ) T) : Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1) := ⟨G t, hG t⟩
  have hl : LipschitzWith (2 * Real.exp (2 * T)).toNNReal g := by
    apply LipschitzWith.of_dist_le_mul
    have hle {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) :
        dist (g s) (g t) ≤ (↑(2 * Real.exp (2 * T)).toNNReal : ℝ) * dist s t := by
      change |G s - G t| ≤ _ * |(s : ℝ) - (t : ℝ)|
      rw [abs_sub_comm (G s), abs_sub_comm (s : ℝ),
        abs_of_nonneg (hd hst).1, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)),
        Real.coe_toNNReal _ (by positivity)]
      exact (hd hst).2
    intro s t
    rcases le_total s t with hst | hts
    · exact hle hst
    · simpa only [dist_comm] using hle hts
  exact ⟨⟨g, hl.continuous⟩, fun _ ↦ rfl, hl, hm⟩

private lemma clock_family_compact {T H : ℝ} (F : ℕ → C(Set.Icc (0 : ℝ) T, Set.Icc (0 : ℝ) H))
    {L : ℝ≥0} (hF : ∀ n, LipschitzWith L (F n)) : IsCompact (closure (Set.range F)) := by
  let D := Set.Icc (0 : ℝ) T
  let E := Set.Icc (0 : ℝ) H
  have : T2Space (UniformOnFun D E {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering <|
      Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_sUnion_of_mem (Set.mem_singleton x)
        isCompact_singleton
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {s : Set D | IsCompact s}) (F := fun f : C(D, E) ↦ (f : D → E))
    (fun _ h ↦ h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · intro A _
    apply Equicontinuous.equicontinuousOn
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ L
    rintro ⟨_, n, rfl⟩
    exact hF n
  · intro _ _ _ _
    exact ⟨Set.univ, isCompact_univ, Set.subset_univ _⟩

private noncomputable def coordinatePath {T : ℝ} (i : Fin 2) (f : C(Set.Icc (0 : ℝ) T, Plane)) :
    C(Set.Icc (0 : ℝ) T, ℝ) :=
  (⟨EuclideanSpace.proj i, (EuclideanSpace.proj i).continuous⟩ : C(Plane, ℝ)).comp f

private lemma continuous_coordinatePath {T : ℝ} (i : Fin 2) :
    Continuous (coordinatePath (T := T) i) :=
  ContinuousMap.continuous_postcomp _

private lemma tight_plane_paths_of_clock_laws
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {T H : ℝ} {U : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, Plane)}
    (hU : ∀ n, AEMeasurable (U n) (P n))
    (F : ℕ → Fin 2 → C(Set.Icc (0 : ℝ) T, Set.Icc (0 : ℝ) H))
    {L : ℝ≥0} (hF : ∀ n i, LipschitzWith L (F n i))
    (V : Fin 2 → A → C(Set.Icc (0 : ℝ) H, ℝ)) (hV : ∀ i, AEMeasurable (V i) μ)
    (G : Fin 2 → C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ))
    (hG : ∀ i, Continuous (G i))
    (hLaw : ∀ n i, (P n).map (coordinatePath i ∘ U n) =
      μ.map (fun a ↦ G i ((V i a).comp (F n i)))) :
    IsTightMeasureSet (Set.range (fun n ↦ (P n).map (U n))) := by
  classical
  let D := Set.Icc (0 : ℝ) T
  let E := Set.Icc (0 : ℝ) H
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hK (i : Fin 2) : ∃ K : Set C(E, ℝ), IsCompact K ∧ (μ.map (V i)) Kᶜ ≤ ε / 2 := by
    obtain ⟨K, hc, hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := μ.map (V i))) (ε / 2)
      (ENNReal.div_pos hε.ne' (by norm_num))
    exact ⟨K, hc, hμ _ (Set.mem_singleton _)⟩
  choose K hKc hKμ using hK
  let Hset (i : Fin 2) := closure (Set.range fun n ↦ F n i)
  let J (i : Fin 2) (p : C(D, E) × C(E, ℝ)) := G i (p.2.comp p.1)
  let K' (i : Fin 2) := J i '' (Hset i ×ˢ K i)
  have hJ (i : Fin 2) : Continuous (J i) := (hG i).comp ContinuousMap.continuous_comp'
  have hK' (i : Fin 2) : IsCompact (K' i) :=
    ((clock_family_compact (fun n ↦ F n i) (fun n ↦ hF n i)).prod (hKc i)).image (hJ i)
  have hsmall (n : ℕ) (i : Fin 2) : ((P n).map (coordinatePath i ∘ U n)) (K' i)ᶜ ≤ ε / 2 := by
    let j (f : C(E, ℝ)) := J i (F n i, f)
    have hj : Continuous j := (hJ i).comp (continuous_const.prodMk continuous_id)
    rw [hLaw n i]
    change (μ.map (j ∘ V i)) (K' i)ᶜ ≤ ε / 2
    rw [← AEMeasurable.map_map_of_aemeasurable hj.measurable.aemeasurable (hV i),
      Measure.map_apply hj.measurable (hK' i).isClosed.measurableSet.compl]
    apply (measure_mono ?_).trans (hKμ i)
    intro f hf
    exact fun hmem ↦ hf ⟨(F n i, f), ⟨subset_closure (Set.mem_range_self _), hmem⟩, rfl⟩
  let pair : C(ℝ × ℝ, Plane) :=
    ⟨fun p ↦ WithLp.toLp 2 ![p.1, p.2], by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd⟩
  let join (p : C(D, ℝ) × C(D, ℝ)) := pair.comp (p.1.prodMk p.2)
  have hjoin : Continuous join :=
    (ContinuousMap.continuous_postcomp pair).comp ContinuousMap.continuous_prodMk'
  let C := join '' (K' 0 ×ˢ K' 1)
  have hC : IsCompact C := ((hK' 0).prod (hK' 1)).image hjoin
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨n, rfl⟩
  let S (i : Fin 2) := coordinatePath i ⁻¹' (K' i)ᶜ
  have hsub : Cᶜ ⊆ S 0 ∪ S 1 := by
    intro f hf
    by_contra hn
    have hp : (coordinatePath 0 f, coordinatePath 1 f) ∈ K' 0 ×ˢ K' 1 := by
      simpa only [S, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not,
        Set.mem_prod] using hn
    apply hf
    refine ⟨(coordinatePath 0 f, coordinatePath 1 f), hp, ?_⟩
    ext t i
    fin_cases i <;> rfl
  have hSi (i : Fin 2) : ((P n).map (U n)) (S i) ≤ ε / 2 := by
    rw [← Measure.map_apply (continuous_coordinatePath i).measurable
      (hK' i).isClosed.measurableSet.compl,
      AEMeasurable.map_map_of_aemeasurable
        (continuous_coordinatePath i).measurable.aemeasurable (hU n)]
    exact hsmall n i
  calc
    ((P n).map (U n)) Cᶜ ≤ ((P n).map (U n)) (S 0 ∪ S 1) := measure_mono hsub
    _ ≤ ((P n).map (U n)) (S 0) + ((P n).map (U n)) (S 1) := measure_union_le _ _
    _ ≤ ε := (add_le_add (hSi 0) (hSi 1)).trans_eq (ENNReal.add_halves _)

private lemma noise_diagonal_bounds (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ θ : ℝ)
    (hN : Complex.normSq (normalizedNoise M lam ω σ) = 2) (i : Fin 2) :
    let D := rotatedNoise M (gatingNoise σ) lam ω θ
    0 ≤ (D * Dᵀ) i i / averagingScale M lam ω σ ^ 2 ∧
      (D * Dᵀ) i i / averagingScale M lam ω σ ^ 2 ≤ 2 := by
  let w := (normalizedNoise M lam ω σ) ^ 2 * Complex.exp (⟨0, 2 * θ⟩ : ℂ)
  have hw : ‖w‖ = 2 := by
    simp only [w, norm_mul, norm_pow, Complex.norm_exp, Real.exp_zero, mul_one]
    rwa [← Complex.normSq_eq_norm_sq]
  have hre := Complex.abs_re_le_norm w
  rw [hw, abs_le] at hre
  simp only [noise_entry M lam ω σ θ hN i i, ite_true]
  fin_cases i
  · change 0 ≤ 1 + (1 / 2) * w.re ∧ 1 + (1 / 2) * w.re ≤ 2
    constructor <;> linarith only [hre.1, hre.2]
  · change 0 ≤ 1 + (-(1 / 2)) * w.re ∧ 1 + (-(1 / 2)) * w.re ≤ 2
    constructor <;> linarith only [hre.1, hre.2]

private lemma continuous_rotatedNoise (M G : Matrix (Fin 2) (Fin 2) ℝ) (lam ω k : ℝ) :
    Continuous (fun u : ℝ ↦ rotatedNoise M G lam ω (k * u)) := by
  have hR : Continuous (fun u : ℝ ↦ rotationMatrix (k * u)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · change Continuous (fun u : ℝ ↦ Real.cos (k * u))
      fun_prop
    · change Continuous (fun u : ℝ ↦ -Real.sin (k * u))
      fun_prop
    · change Continuous (fun u : ℝ ↦ Real.sin (k * u))
      fun_prop
    · change Continuous (fun u : ℝ ↦ Real.cos (k * u))
      fun_prop
  unfold rotatedNoise
  fun_prop

private lemma inverse_exponential_clock {T : ℝ} :
    ∃ q : C(Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1), Set.Icc (0 : ℝ) T),
      Monotone q ∧ ∀ t, Real.exp (2 * (q t : ℝ)) = 1 + (t : ℝ) := by
  let g (t : Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1)) : ℝ := Real.log (1 + (t : ℝ)) / 2
  have hp (t : Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1)) : 0 < 1 + (t : ℝ) :=
    by linarith [t.property.1]
  have hg (t : Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1)) : g t ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨div_nonneg (Real.log_nonneg (by linarith [t.property.1])) (by norm_num), ?_⟩
    have hh := Real.log_le_log (hp t) (show 1 + (t : ℝ) ≤ Real.exp (2 * T) by
      linarith [t.property.2])
    rw [Real.log_exp] at hh
    dsimp only [g]
    linarith
  have hc : Continuous g := by
    unfold g
    exact ((continuous_const.add continuous_subtype_val).log (fun t ↦ (hp t).ne')).div_const _
  refine ⟨⟨fun t ↦ ⟨g t, hg t⟩, hc.subtype_mk _⟩, ?_, ?_⟩
  · intro s t hst
    change g s ≤ g t
    exact div_le_div_of_nonneg_right (Real.log_le_log (hp s) (by gcongr)) (by norm_num)
  · intro t
    change Real.exp (2 * (Real.log (1 + (t : ℝ)) / 2)) = _
    rw [show ∀ r : ℝ, 2 * (r / 2) = r by intro r; ring]
    exact Real.exp_log (hp t)

private lemma gaussian_ou_clock_tightness
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) (x : Plane)
    {U : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, Plane)} {S : A → C(Set.Icc (0 : ℝ) T, Plane)}
    (hUm : ∀ n, AEMeasurable (U n) (P n)) (hSm : AEMeasurable S μ)
    (hUG : ∀ n, IsGaussianProcess (fun t a ↦ U n a t) (P n))
    (hSG : IsGaussianProcess (fun t a ↦ S a t) μ)
    (hS0 : ∀ᵐ a ∂μ, S a ⟨0, le_rfl, hT⟩ = x)
    (hUmean : ∀ n (t : Set.Icc (0 : ℝ) T) (i : Fin 2),
      (∫ a, U n a t i ∂P n) = Real.exp (-(t : ℝ)) * x i)
    (hSmean : ∀ (t : Set.Icc (0 : ℝ) T) (i : Fin 2),
      (∫ a, S a t i ∂μ) = Real.exp (-(t : ℝ)) * x i)
    (hScov : ∀ (s t : Set.Icc (0 : ℝ) T) (i : Fin 2),
      cov[fun a ↦ S a s i, fun a ↦ S a t i; μ] =
        (Real.exp (-|(t : ℝ) - (s : ℝ)|) - Real.exp (-((s : ℝ) + (t : ℝ)))) / 2)
    (f : ℕ → Fin 2 → ℝ → ℝ) (hf : ∀ n i, Continuous (f n i))
    (hb : ∀ n i u, u ∈ Set.Icc (0 : ℝ) T → 0 ≤ f n i u ∧ f n i u ≤ 2 * Real.exp (2 * u))
    (hUcov : ∀ n (s t : Set.Icc (0 : ℝ) T) (i : Fin 2),
      cov[fun a ↦ U n a s i, fun a ↦ U n a t i; P n] =
        Real.exp (-((s : ℝ) + (t : ℝ))) * (∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ), f n i u)) :
    IsTightMeasureSet (Set.range (fun n ↦ (P n).map (U n))) := by
  classical
  let D := Set.Icc (0 : ℝ) T
  let H := Set.Icc (0 : ℝ) (Real.exp (2 * T) - 1)
  let t0 : D := ⟨0, le_rfl, hT⟩
  choose F hF hl hmono using fun n i ↦ integral_clock (hf n i) (hb n i)
  obtain ⟨q, hq, hqe⟩ := inverse_exponential_clock (T := T)
  let growth : C(D, ℝ) := ⟨fun t ↦ Real.exp (t : ℝ), by fun_prop⟩
  let decay : C(D, ℝ) := ⟨fun t ↦ Real.exp (-(t : ℝ)), by fun_prop⟩
  let c (i : Fin 2) : C(D, ℝ) := ContinuousMap.const D (x i)
  let V (i : Fin 2) (a : A) : C(H, ℝ) :=
    (Real.sqrt 2 • (growth * coordinatePath i (S a) - c i)).comp q
  let G (i : Fin 2) (g : C(D, ℝ)) := decay * (c i + g)
  have hV (i : Fin 2) : AEMeasurable (V i) μ := by
    have hcont : Continuous (fun s : C(D, Plane) ↦
        (Real.sqrt 2 • (growth * coordinatePath (T := T) i s - c i)).comp q) := by
      apply (ContinuousMap.continuous_precomp q).comp
      exact (continuous_const : Continuous (fun _ : C(D, Plane) ↦ Real.sqrt 2)).smul
        (((continuous_const : Continuous (fun _ : C(D, Plane) ↦ growth)).mul
          (continuous_coordinatePath (T := T) i)).sub continuous_const)
    exact hcont.measurable.comp_aemeasurable hSm
  have hG (i : Fin 2) : Continuous (G i) :=
    continuous_const.mul (continuous_const.add continuous_id)
  refine tight_plane_paths_of_clock_laws hUm F hl V hV G hG ?_
  intro n i
  let W (a : A) := G i ((V i a).comp (F n i))
  let p (t : D) := q (F n i t)
  let d (t : D) := Real.exp (-(t : ℝ))
  let k (t : D) := d t * Real.sqrt 2 * Real.exp (p t : ℝ)
  let b (t : D) := d t * (1 - Real.sqrt 2) * x i
  have hp (s t : D) : min (p s : ℝ) (p t : ℝ) = (p (min s t) : ℝ) := by
    have hm : Monotone p := hq.comp (hmono n i)
    rw [hm.map_min (a := s) (b := t)]
    rfl
  have hW (a : A) (t : D) : W a t = k t * S a (p t) i + b t := by
    change Real.exp (-(t : ℝ)) *
      (x i + Real.sqrt 2 * (Real.exp (p t : ℝ) * S a (p t) i - x i)) = _
    dsimp only [k, b, d]
    ring
  have hWm : AEMeasurable W μ :=
    (hG i).measurable.comp_aemeasurable
      ((ContinuousMap.continuous_precomp (F n i)).measurable.comp_aemeasurable (hV i))
  have hWG : IsGaussianProcess (fun t a ↦ W a t) μ := by
    have hlin : IsGaussianProcess (fun t a ↦
        k t * S a (p t) i + (d t * (1 - Real.sqrt 2)) * S a t0 i) μ := by
      apply hSG.of_isGaussianProcess
      intro t
      let I : Finset D := {p t, t0}
      let L : (I → Plane) →ₗ[ℝ] ℝ :=
        { toFun v := k t * v ⟨p t, by simp [I]⟩ i +
            (d t * (1 - Real.sqrt 2)) * v ⟨t0, by simp [I]⟩ i
          map_add' v w := by simp [mul_add]; ring
          map_smul' r v := by simp; ring }
      exact ⟨I, L.toContinuousLinearMap, fun a ↦ rfl⟩
    apply hlin.congr
    intro t
    filter_upwards [hS0] with a ha
    rw [hW, show S a t0 = x from ha]
  have hSInt (t : D) : Integrable (fun a ↦ S a t i) μ :=
    ((hSG.hasGaussianLaw_eval t).map_fun (EuclideanSpace.proj i)).integrable
  refine gaussian_scalar_path_law_eq (V := coordinatePath i ∘ U n) (W := W)
    ((continuous_coordinatePath i).measurable.comp_aemeasurable (hUm n)) hWm
    ((hUG n).comp_left (fun _ ↦ EuclideanSpace.proj i)) hWG ?_ ?_
  · intro t
    change (∫ a, U n a t i ∂P n) = ∫ a, W a t ∂μ
    rw [hUmean]
    simp_rw [hW]
    rw [integral_add ((hSInt (p t)).const_mul _) (integrable_const _),
      integral_const_mul, hSmean, integral_const, probReal_univ, one_smul]
    dsimp only [k, b, d]
    have he : Real.exp (p t : ℝ) * Real.exp (-(p t : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -Real.exp (-(t : ℝ)) * Real.sqrt 2 * x i * he
  · intro s t
    change cov[fun a ↦ U n a s i, fun a ↦ U n a t i; P n] =
      cov[fun a ↦ W a s, fun a ↦ W a t; μ]
    rw [hUcov]
    simp_rw [hW]
    rw [covariance_add_const_left ((hSInt (p s)).const_mul _),
      covariance_add_const_right ((hSInt (p t)).const_mul _),
      covariance_const_mul_left, covariance_const_mul_right, hScov,
      ← ou_covariance_diagonal, hp, hqe, add_sub_cancel_left, hF]
    have he : Real.exp (p s : ℝ) * Real.exp (p t : ℝ) *
        Real.exp (-((p s : ℝ) + (p t : ℝ))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by norm_num [← pow_two, Real.sq_sqrt]
    dsimp only [k, d]
    rw [neg_add, Real.exp_add]
    linear_combination - (Real.exp (-(s : ℝ)) * Real.exp (-(t : ℝ)) *
      (∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ), f n i u)) *
        ((Real.sqrt 2 * Real.sqrt 2 / 2) * he + hs / 2)

end Helpers

/-- Stochastic averaging for the linearized Morris–Lecar diffusion near its stable focus. For any
sequence of stable-focus matrices with eigenvalues `-λ n ± i ω n`, positive `λ n`, `ω n`, and
gating-noise amplitudes `σ n`, assume `λ n / ω n → 0`. The eigenvalue condition is expressed by the
real trace and determinant identities. The source's `Q n = focusBasis (M n) (lam n) (ω n)` is
invertible and conjugates the drift to the damped clockwise rotation
`(Q n)⁻¹ * M n * Q n = !![-lam n, ω n; -ω n, -lam n]`. With
`B n = transformedCovariance (M n) (lam n) (ω n) (σ n)`, the scale
`τ n = averagingScale (M n) (lam n) (ω n) (σ n)` is positive and
`τ n ^ 2 = trace (B n) / 2 = -(σ n ^ 2 * M n 0 1) / (2 * ω n ^ 2 * M n 1 0)`.

The linear SDE is specified by its equivalent continuous Gaussian solution law:
`hXGaussian`, `hXMean`, and `hXCovariance` give joint Gaussianity, the matrix-exponential
mean from the scaled deterministic initial state, and the stochastic-convolution
covariance. Probability measures, almost surely continuous paths, and measurable
continuous-path random variables are explicit standard probabilistic conditions.
The limit's joint Gaussianity, mean, and coordinate cross-covariances specify the
standard two-dimensional OU law from the same arbitrary fixed `x`, including independent
coordinate noises. These conditions specify laws rather than assuming averaging.

The initial state is `X n 0 = (τ n / √(lam n)) • Q n x`, and almost surely
`U n t = (√(lam n) / τ n) • (rotationMatrix (ω n * t / lam n) * (Q n)⁻¹) (X n (t / lam n))` for
`t ∈ [0,T]`, so `U n 0 = x`. On every finite interval `[0,T]`, these paths `U n` converge in law to
this OU process in `C([0,T], Plane)`, whose compact-open topology is the uniform topology. The final
identity reconstructs the original process exactly from `U n` at slow time; replacing `U n` by its
OU limit is the distributional meaning of `X_t ≈ (τ / √λ) Q R_{-ωt} S_{λt}`, not an exact equality
with `S` or a pathwise limit.

Source: Susanne Ditlevsen and Priscilla Greenwood, "The Morris–Lecar neuron model embeds
a leaky integrate-and-fire model", Journal of Mathematical Biology 67 (2013), 239–259,
https://doi.org/10.1007/s00285-012-0552-7; preprint arXiv:1108.0073 (2011), Sections 3–4,
linear system, equations (tau2), (dUt), Theorem 1 (Baxendale–Greenwood averaging), and
equation (Xapprox), https://doi.org/10.48550/arXiv.1108.0073. -/
public theorem morris_lecar_ou_modulated_rotation
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Ω' : Type*) [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ : ℕ → ℝ)
    (hlam : ∀ n, 0 < lam n) (hω : ∀ n, 0 < ω n) (hσ : ∀ n, 0 < σ n)
    (hTrace : ∀ n, (M n).trace = -2 * lam n)
    (hDet : ∀ n, (M n).det = lam n ^ 2 + ω n ^ 2)
    (hRatio : Tendsto (fun n ↦ lam n / ω n) atTop (𝓝 0))
    (x : Plane) (X : (n : ℕ) → ℝ≥0 → Ω n → Plane)
    (hXContinuous : ∀ n, ∀ᵐ a ∂P n, Continuous (fun t ↦ X n t a))
    (hXGaussian : ∀ n, IsGaussianProcess (X n) (P n))
    (hXInitial : ∀ n, ∀ᵐ a ∂P n,
      X n 0 a = (averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n)) •
        (focusBasis (M n) (lam n) (ω n)).toEuclideanLin x)
    (hXMean : ∀ n (t : ℝ≥0) (i : Fin 2),
      (∫ a, X n t a i ∂P n) =
        ((NormedSpace.exp ((t : ℝ) • M n)).toEuclideanLin
          ((averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n)) •
            (focusBasis (M n) (lam n) (ω n)).toEuclideanLin x)) i)
    (hXCovariance : ∀ n (s t : ℝ≥0) (i j : Fin 2),
      cov[fun a ↦ X n s a i, fun a ↦ X n t a j; P n] =
        linearCovariance (M n) (gatingNoise (σ n)) s t i j)
    (T : ℝ) (hT : 0 ≤ T)
    (U : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, Plane))
    (hUMeasurable : ∀ n, AEMeasurable (U n) (P n))
    (hU : ∀ n, ∀ᵐ a ∂P n, ∀ t : Set.Icc (0 : ℝ) T,
      U n a t = (Real.sqrt (lam n) / averagingScale (M n) (lam n) (ω n) (σ n)) •
        (rotationMatrix (ω n * (t : ℝ) / lam n) *
          (focusBasis (M n) (lam n) (ω n))⁻¹).toEuclideanLin
            (X n ((t : ℝ) / lam n).toNNReal a))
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
        else 0) :
    (∀ n, (focusBasis (M n) (lam n) (ω n)).det ≠ 0 ∧
      (focusBasis (M n) (lam n) (ω n))⁻¹ * M n * focusBasis (M n) (lam n) (ω n) =
        !![-lam n, ω n; -ω n, -lam n] ∧
      0 < averagingScale (M n) (lam n) (ω n) (σ n) ∧
      averagingScale (M n) (lam n) (ω n) (σ n) ^ 2 =
        (transformedCovariance (M n) (lam n) (ω n) (σ n)).trace / 2 ∧
      averagingScale (M n) (lam n) (ω n) (σ n) ^ 2 =
        -(σ n ^ 2 * M n 0 1) / (2 * ω n ^ 2 * M n 1 0)) ∧
    (∀ n, ∀ᵐ a ∂P n, U n a ⟨0, le_rfl, hT⟩ = x) ∧
    TendstoInDistribution U atTop S P P' ∧
    (∀ n, ∀ᵐ a ∂P n, ∀ t : Set.Icc (0 : ℝ) T,
      X n ((t : ℝ) / lam n).toNNReal a =
        (averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n)) •
          (focusBasis (M n) (lam n) (ω n) *
            rotationMatrix (-ω n * (t : ℝ) / lam n)).toEuclideanLin (U n a t))
    := by
  have hFocus (n : ℕ) := focus_identities (M n) (lam n) (ω n) (σ n)
    (hω n) (hσ n) (hTrace n) (hDet n)
  have hInitial : ∀ n, ∀ᵐ a ∂P n, U n a ⟨0, le_rfl, hT⟩ = x := by
    intro n
    filter_upwards [hU n, hXInitial n, hXContinuous n] with a hu hx _
    have hQ := isUnit_iff_ne_zero.mpr (hFocus n).1
    have hτ := (hFocus n).2.2.1.ne'
    have hsqrt := (Real.sqrt_pos.2 (hlam n)).ne'
    have hscale : Real.sqrt (lam n) / averagingScale (M n) (lam n) (ω n) (σ n) *
        (averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n)) = 1 := by
      field_simp
    rw [hu, show ((⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T) : ℝ) = 0 from rfl,
      mul_zero, zero_div, rotation_zero, one_mul, Real.toNNReal_zero, hx, map_smul,
      smul_smul, hscale, one_smul, ← euclidean_mul_apply, Matrix.nonsing_inv_mul _ hQ,
      euclidean_one_apply]
  refine ⟨hFocus, hInitial, ?_, ?_⟩
  swap
  · intro n
    filter_upwards [hU n] with a hu t
    have hQ := isUnit_iff_ne_zero.mpr (hFocus n).1
    have hτ := (hFocus n).2.2.1.ne'
    have hsqrt := (Real.sqrt_pos.2 (hlam n)).ne'
    have hscale : averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n) *
        (Real.sqrt (lam n) / averagingScale (M n) (lam n) (ω n) (σ n)) = 1 := by
      field_simp
    rw [hu, map_smul, smul_smul, hscale, one_smul, ← euclidean_mul_apply,
      neg_mul, neg_div, mul_assoc (focusBasis _ _ _), ← mul_assoc (rotationMatrix _),
      rotation_neg_mul, one_mul, Matrix.mul_nonsing_inv _ hQ, euclidean_one_apply]
  have hUGaussian (n : ℕ) : IsGaussianProcess (fun t a ↦ U n a t) (P n) := by
    let r (t : Set.Icc (0 : ℝ) T) := ((t : ℝ) / lam n).toNNReal
    let L (t : Set.Icc (0 : ℝ) T) : Plane →L[ℝ] Plane :=
      (Real.sqrt (lam n) / averagingScale (M n) (lam n) (ω n) (σ n)) •
        (rotationMatrix (ω n * (t : ℝ) / lam n) *
          (focusBasis (M n) (lam n) (ω n))⁻¹).toEuclideanLin.toContinuousLinearMap
    apply (((hXGaussian n).comp_right r).comp_left L).congr
    intro t
    filter_upwards [hU n] with a ha
    exact (ha t).symm
  have hUMean (n : ℕ) (t : Set.Icc (0 : ℝ) T) :
      (∫ a, U n a t ∂P n) = Real.exp (-(t : ℝ)) • x := by
    let Q := focusBasis (M n) (lam n) (ω n)
    let τ := averagingScale (M n) (lam n) (ω n) (σ n)
    let r : ℝ≥0 := ((t : ℝ) / lam n).toNNReal
    let A := rotationMatrix (ω n * (t : ℝ) / lam n) * Q⁻¹
    let E := NormedSpace.exp ((r : ℝ) • M n)
    have hXint : Integrable (X n r) (P n) := ((hXGaussian n).hasGaussianLaw_eval r).integrable
    have hXm : (∫ a, X n r a ∂P n) =
        E.toEuclideanLin ((τ / Real.sqrt (lam n)) • Q.toEuclideanLin x) := by
      ext i
      exact ((EuclideanSpace.proj i).integral_comp_comm hXint).symm.trans (hXMean n r i)
    have hr : (r : ℝ) = (t : ℝ) / lam n :=
      Real.coe_toNNReal _ (div_nonneg t.property.1 (hlam n).le)
    have ht : lam n * (r : ℝ) = (t : ℝ) := by
      rw [hr]
      field_simp [(hlam n).ne']
    have hAE : A * E * Q = Real.exp (-(t : ℝ)) • 1 := by
      dsimp only [A, E]
      have hp := rotating_propagator (M n) (lam n) (ω n) (r : ℝ) 0
        (hFocus n).1 (hFocus n).2.1
      simp only [sub_zero, ht, mul_zero, rotation_zero, one_mul] at hp
      rw [mul_div_assoc, ← hr, hp, Matrix.smul_mul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hFocus n).1)]
    have hτ : τ ≠ 0 := (hFocus n).2.2.1.ne'
    have hsqrt := (Real.sqrt_pos.2 (hlam n)).ne'
    have hc : Real.sqrt (lam n) / τ * (τ / Real.sqrt (lam n)) = 1 := by field_simp
    calc
      (∫ a, U n a t ∂P n) =
          ∫ a, (Real.sqrt (lam n) / τ) • A.toEuclideanLin (X n r a) ∂P n := by
        apply integral_congr_ae
        filter_upwards [hU n] with a ha
        exact ha t
      _ = (Real.sqrt (lam n) / τ) • A.toEuclideanLin (∫ a, X n r a ∂P n) := by
        rw [integral_smul]
        congr 1
        exact A.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hXint
      _ = _ := by
        rw [hXm, map_smul, map_smul, smul_smul, hc, one_smul, ← euclidean_mul_apply,
          ← euclidean_mul_apply, hAE, map_smul]
        change Real.exp (-(t : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = _
        rw [euclidean_one_apply]
  have hUCovariance (n : ℕ) (s t : Set.Icc (0 : ℝ) T) (i j : Fin 2) :
      cov[fun a ↦ U n a s i, fun a ↦ U n a t j; P n] =
        Real.exp (-((s : ℝ) + (t : ℝ))) * (∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ),
          (Real.exp (2 * u) / averagingScale (M n) (lam n) (ω n) (σ n) ^ 2) *
            (rotatedNoise (M n) (gatingNoise (σ n)) (lam n) (ω n) (ω n / lam n * u) *
              (rotatedNoise (M n) (gatingNoise (σ n)) (lam n) (ω n) (ω n / lam n * u))ᵀ) i j) := by
    let r (q : Set.Icc (0 : ℝ) T) := ((q : ℝ) / lam n).toNNReal
    let τ := averagingScale (M n) (lam n) (ω n) (σ n)
    let c := Real.sqrt (lam n) / τ
    let L (q : Set.Icc (0 : ℝ) T) :=
      rotationMatrix (ω n * (q : ℝ) / lam n) * (focusBasis (M n) (lam n) (ω n))⁻¹
    have hEq (q : Set.Icc (0 : ℝ) T) (k : Fin 2) :
        (fun a ↦ U n a q k) =ᵐ[P n] fun a ↦ c * ((L q).toEuclideanLin (X n (r q) a)) k := by
      filter_upwards [hU n] with a ha
      exact congrArg (fun z : Plane ↦ z k) (ha q)
    rw [covariance_eq_of_ae_eq (hEq s i) (hEq t j),
      covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc, ← pow_two]
    rw [covariance_euclidean_map ((hXGaussian n).hasGaussianLaw_eval (r s))
      ((hXGaussian n).hasGaussianLaw_eval (r t)) _ _ _ (hXCovariance n (r s) (r t))]
    have hr (q : Set.Icc (0 : ℝ) T) : (r q : ℝ) = (q : ℝ) / lam n :=
      Real.coe_toNNReal _ (div_nonneg q.property.1 (hlam n).le)
    rw [hr s, hr t]
    change (c ^ 2 • (L s * linearCovariance (M n) (gatingNoise (σ n))
      ((s : ℝ) / lam n) ((t : ℝ) / lam n) * (L t)ᵀ)) i j = _
    dsimp only [c, τ, L]
    rw [rescaled_rotating_covariance _ _ _ _ _ _ _ (hlam n) (hFocus n).1 (hFocus n).2.1]
    let E := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    let F (u : ℝ) := (Real.exp (2 * u) / τ ^ 2) •
      (rotatedNoise (M n) (gatingNoise (σ n)) (lam n) (ω n) (ω n / lam n * u) *
        (rotatedNoise (M n) (gatingNoise (σ n)) (lam n) (ω n) (ω n / lam n * u))ᵀ)
    change Real.exp (-((s : ℝ) + (t : ℝ))) * E (∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ), F u) =
      Real.exp (-((s : ℝ) + (t : ℝ))) * (∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ), E (F u))
    have hF : Continuous F := by
      have hD := continuous_rotatedNoise (M n) (gatingNoise (σ n)) (lam n) (ω n) (ω n / lam n)
      unfold F
      fun_prop
    exact congrArg (fun y : ℝ ↦ Real.exp (-((s : ℝ) + (t : ℝ))) * y)
      (E.intervalIntegral_comp_comm
        (hF.intervalIntegrable (μ := volume) 0 (min (s : ℝ) (t : ℝ)))).symm
  have hCovLimit (s t : Set.Icc (0 : ℝ) T) (i j : Fin 2) :
      Tendsto (fun n ↦ cov[fun a ↦ U n a s i, fun a ↦ U n a t j; P n]) atTop
        (𝓝 cov[fun a ↦ S a s i, fun a ↦ S a t j; P']) := by
    let m := min (s : ℝ) (t : ℝ)
    let z (n : ℕ) := normalizedNoise (M n) (lam n) (ω n) (σ n)
    let k (n : ℕ) := 2 * (ω n / lam n)
    let f (n : ℕ) := ∫ u in (0 : ℝ)..m, (z n) ^ 2 * Complex.exp ((⟨2, k n⟩ : ℂ) * u)
    have hN (n : ℕ) : Complex.normSq (z n) = 2 :=
      normalizedNoise_normSq _ _ _ _ (hFocus n).2.2.1 (hFocus n).2.2.2.1
    have hbound (n : ℕ) : ‖f n‖ ≤ (Real.exp (2 * m) + 1) * (lam n / ω n) := by
      convert oscillatory_noise_integral (z n) (hN n) (k n) m (by
        dsimp [k]
        exact mul_pos (by norm_num) (div_pos (hω n) (hlam n))) using 1
      dsimp [k]
      field_simp [(hlam n).ne', (hω n).ne']
    have hsmall : Tendsto f atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [dist_zero_right]
      apply squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      simpa using hRatio.const_mul (Real.exp (2 * m) + 1)
    have hE : Tendsto (fun n ↦ harmonicEntry i j (f n)) atTop (𝓝 0) := by
      simpa only [map_zero, Function.comp_def] using
        ((harmonicEntry i j).continuous.tendsto 0).comp hsmall
    have hCov (n : ℕ) :
        cov[fun a ↦ U n a s i, fun a ↦ U n a t j; P n] =
          cov[fun a ↦ S a s i, fun a ↦ S a t j; P'] +
            Real.exp (-((s : ℝ) + (t : ℝ))) * harmonicEntry i j (f n) := by
      rw [hUCovariance, integrated_noise_entry _ _ _ _ _ (hN n), hSCovariance, mul_add]
      congr 1
      by_cases hij : i = j
      · simpa only [hij, ite_true] using ou_covariance_diagonal (s : ℝ) (t : ℝ)
      · simp [hij]
    simp_rw [hCov]
    simpa only [mul_zero, add_zero] using
      (hE.const_mul (Real.exp (-((s : ℝ) + (t : ℝ))))).const_add
        (cov[fun a ↦ S a s i, fun a ↦ S a t j; P'])
  have hMu (n : ℕ) (t : Set.Icc (0 : ℝ) T) (i : Fin 2) :
      (∫ a, U n a t i ∂P n) = Real.exp (-(t : ℝ)) * x i := by
    calc
      _ = (EuclideanSpace.proj i) (∫ a, U n a t ∂P n) :=
        (EuclideanSpace.proj i).integral_comp_comm
          ((hUGaussian n).hasGaussianLaw_eval t).integrable
      _ = _ := by rw [hUMean n t]; rfl
  have hFinite (I : Finset (Set.Icc (0 : ℝ) T)) :
      TendstoInDistribution (fun n a ↦ I.restrict (fun t ↦ U n a t)) atTop
        (fun a ↦ I.restrict (fun t ↦ S a t)) P P' := by
    apply gaussian_process_finite_evaluations hUGaussian hSGaussian _ hCovLimit
    intro t i
    simp_rw [hMu, hSMean]
    exact tendsto_const_nhds
  let laws (n : ℕ) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, Plane) :=
    ⟨(P n).map (U n), inferInstance⟩
  let limitLaw : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, Plane) := ⟨P'.map S, inferInstance⟩
  refine ⟨hUMeasurable, hSMeasurable, ?_⟩
  apply tendsto_continuousPath_of_tight_of_finset_eval T laws limitLaw
  swap
  · intro I
    let e (f : C(Set.Icc (0 : ℝ) T, Plane)) := I.restrict (fun t ↦ f t)
    have he : Measurable e :=
      Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval (t : Set.Icc (0 : ℝ) T)
    have hn (n : ℕ) : (laws n).map e =
        ⟨(P n).map (fun a ↦ e (U n a)), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact AEMeasurable.map_map_of_aemeasurable he.aemeasurable (hUMeasurable n)
    have hlim : limitLaw.map e = ⟨P'.map (fun a ↦ e (S a)), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact AEMeasurable.map_map_of_aemeasurable he.aemeasurable hSMeasurable
    simpa only [e, hn, hlim] using (hFinite I).tendsto
  let f (n : ℕ) (i : Fin 2) (u : ℝ) :=
    let D := rotatedNoise (M n) (gatingNoise (σ n)) (lam n) (ω n) (ω n / lam n * u)
    (Real.exp (2 * u) / averagingScale (M n) (lam n) (ω n) (σ n) ^ 2) * (D * Dᵀ) i i
  have hf (n : ℕ) (i : Fin 2) : Continuous (f n i) := by
    have hD := continuous_rotatedNoise (M n) (gatingNoise (σ n)) (lam n) (ω n) (ω n / lam n)
    dsimp only [f]
    fun_prop
  have hb (n : ℕ) (i : Fin 2) (u : ℝ) :
      0 ≤ f n i u ∧ f n i u ≤ 2 * Real.exp (2 * u) := by
    have hN := normalizedNoise_normSq _ _ _ _ (hFocus n).2.2.1 (hFocus n).2.2.2.1
    obtain ⟨ha, hb⟩ := noise_diagonal_bounds _ _ _ _ (ω n / lam n * u) hN i
    dsimp only [f]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact ⟨mul_nonneg (Real.exp_pos _).le ha, by
      rw [mul_comm (2 : ℝ) (Real.exp (2 * u))]
      exact mul_le_mul_of_nonneg_left hb (Real.exp_pos (2 * u)).le⟩
  have htight := gaussian_ou_clock_tightness hT x hUMeasurable hSMeasurable hUGaussian hSGaussian
    hSInitial hMu hSMean (fun s t i ↦ by simpa using hSCovariance s t i i) f hf
    (fun n i u _ ↦ hb n i u) (fun n s t i ↦ hUCovariance n s t i i)
  convert htight using 1
  ext ν
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨q, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨laws n, ⟨n, rfl⟩, rfl⟩


end WantedExt.Biology.MorrisLecarAveragingWanted
