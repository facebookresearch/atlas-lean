/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WignerSemicircle
public import MathlibExt.Probability.LogarithmicPotential

import all MathlibExt.Probability.LogarithmicPotential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Girko's Hermitization identity

Off the spectrum, the product of the distances to the characteristic roots and the product of
the singular values of the shifted matrix both equal the absolute value of its determinant.
Taking logarithms identifies their empirical averages, including algebraic multiplicities.
-/

open MeasureTheory
open scoped ENNReal NNReal Matrix
open WantedExt.Probability.LogarithmicPotential
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem

namespace WantedExt.Probability.GirkoHermitization

public noncomputable def empiricalEigenvalueMeasure {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) : Measure ℂ :=
  (N : ℝ≥0∞)⁻¹ • (((Matrix.charpoly A).roots.map Measure.dirac).sum)

public noncomputable def empiricalSingularValueMeasure {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Measure ℝ :=
  (empiricalSpectralMeasureHerm
    (Matrix.isHermitian_conjTranspose_mul_self (A - z • 1))).map Real.sqrt

private noncomputable abbrev logDist (z w : ℂ) := ENNReal.log (ENNReal.ofReal ‖z - w‖)

-- Keep both parts finite before subtracting in `EReal`.
private lemma log_parts (s : Multiset ℂ) (z : ℂ)
    (hs : (s.map fun w => ‖z - w‖).prod ≠ 0) :
    ∃ a b : ℝ≥0,
      (∫⁻ w, (-(logDist z w)).toENNReal ∂(s.map Measure.dirac).sum) = a ∧
      (∫⁻ w, (logDist z w).toENNReal ∂(s.map Measure.dirac).sum) = b ∧
      (a : ℝ) - b = -Real.log (s.map fun w => ‖z - w‖).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_ne_zero_iff] at hs
    obtain ⟨a, b, ha, hb, hab⟩ := ih hs.2
    let x := Real.log ‖z - w‖
    have hx : logDist z w = (x : EReal) :=
      ENNReal.log_ofReal_of_pos (lt_of_le_of_ne (norm_nonneg _) hs.1.symm)
    refine ⟨(-x).toNNReal + a, x.toNNReal + b, ?_, ?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons, lintegral_add_measure, lintegral_dirac,
        hx, ← EReal.coe_neg, EReal.real_coe_toENNReal, ha, ENNReal.coe_add, ENNReal.ofReal]
    · simp only [Multiset.map_cons, Multiset.sum_cons, lintegral_add_measure, lintegral_dirac,
        hx, EReal.real_coe_toENNReal, hb, ENNReal.coe_add, ENNReal.ofReal]
    · simp only [Multiset.map_cons, Multiset.prod_cons, Real.log_mul hs.1 hs.2, NNReal.coe_add,
        Real.coe_toNNReal']
      change max (-x) 0 + a - (max x 0 + b) = -(x + _)
      grind

private lemma potential_eq_log_det {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (hz : (A - z • 1).det ≠ 0) : logarithmicPotential (empiricalEigenvalueMeasure A) z =
      ↑(-((N : ℝ)⁻¹ * Real.log ‖(A - z • 1).det‖)) := by
  have hp : (A.charpoly.roots.map fun w => ‖z - w‖).prod = ‖(A - z • 1).det‖ := calc
    _ = ‖A.charpoly.eval z‖ := by
      rw [(IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic,
        Multiset.norm_prod, Multiset.map_map]
      rfl
    _ = _ := by
      have hscalar : Matrix.scalar (Fin N) z = z • 1 := by
        rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
      rw [Matrix.eval_charpoly, hscalar, ← neg_sub A (z • 1), Matrix.det_neg]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  obtain ⟨a, b, ha, hb, hab⟩ := log_parts A.charpoly.roots z (hp ▸ norm_ne_zero_iff.mpr hz)
  have hc : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have scale (u : ℝ≥0) : (((N : ℝ≥0∞)⁻¹ * u : ℝ≥0∞) : EReal) = ↑((N : ℝ)⁻¹ * (u : ℝ)) := by
    rw [← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top hc ENNReal.coe_ne_top)]
    simp
  simp only [logDist] at ha hb
  simp only [logarithmicPotential, empiricalEigenvalueMeasure, lintegral_smul_measure,
    smul_eq_mul, ha, hb, scale, ← EReal.coe_sub, ← mul_sub, hab, hp, mul_neg]

private lemma log_singular_values {N : ℕ} [NeZero N] (B : Matrix (Fin N) (Fin N) ℂ)
    (hB : B.det ≠ 0) :
    (∫ x, Real.log x ∂(empiricalSpectralMeasureHerm
      (Matrix.isHermitian_conjTranspose_mul_self B)).map Real.sqrt) =
      (N : ℝ)⁻¹ * Real.log ‖B.det‖ := by
  let H := Matrix.isHermitian_conjTranspose_mul_self B
  have hn (i : Fin N) : 0 ≤ H.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i
  have hp : ∏ i, H.eigenvalues i = ‖B.det‖ ^ 2 := by
    have hd : (Bᴴ * B).det = ∏ i, (H.eigenvalues i : ℂ) := H.det_eq_prod_eigenvalues
    simpa only [norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _),
      Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, sq] using
      congrArg (fun u : ℂ => ‖u‖) hd.symm
  have hne : ∏ i, H.eigenvalues i ≠ 0 := hp ▸ pow_ne_zero _ (norm_ne_zero_iff.mpr hB)
  have hint (i : Fin N) : Integrable (fun x => Real.log (Real.sqrt x))
      (Measure.dirac (H.eigenvalues i)) := integrable_dirac eNorm_lt_top
  rw [integral_map (by fun_prop : Measurable Real.sqrt).aemeasurable
    Real.measurable_log.aestronglyMeasurable, empiricalSpectralMeasureHerm, integral_smul_measure,
    integral_finsetSum_measure fun i _ => hint i]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  change (N : ℝ)⁻¹ * ∑ i, Real.log √(H.eigenvalues i) = _
  simp_rw [Real.log_sqrt (hn _)]
  rw [← Finset.sum_div, ← Real.log_prod (Finset.prod_ne_zero_iff.mp hne), hp, Real.log_pow]
  ring

/-- **Girko's Hermitization identity.** The logarithmic potential of the empirical eigenvalue
measure of a square complex matrix is determined by the empirical singular-value measures of
the shifted matrices. Let `A` be an `N × N` complex matrix with `N ≥ 1`, with empirical
eigenvalue measure `μ_A = N⁻¹ ∑ δ_λ` over the roots `λ` of the characteristic polynomial of
`A` (the eigenvalues with algebraic multiplicity), and let `z ∈ ℂ` lie outside the spectrum
of `A`. Let `ν` be the empirical singular-value measure of `A - zI`, the image of the
empirical spectral measure of `(A - zI)ᴴ * (A - zI)` under `√·`. Then
`U_{μ_A}(z) = -N⁻¹ log |det (A - zI)| = -∫ log x dν(x)`.

The hypothesis `hz : (A - z • 1).det ≠ 0` states that `z` is not in the spectrum of `A`;
`N ≥ 1` is supplied as `[NeZero N]` (for `N = 0` the measures would be degenerate). Since
`ν` is supported on `[0, ∞)` — on `(0, ∞)` under `hz` — the integral over the whole line is
the integral over `[0, ∞)`.

Sources: T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132,
American Mathematical Society (2012), Chapter 2, §2.8, Lemma 2.8.1,
https://doi.org/10.1090/gsm/132; C. Bordenave and D. Chafaï, *Around the circular law*,
Probab. Surv. 9 (2012), 1–89, §4.1, Equation (4.7), and Lemma 4.3,
https://doi.org/10.1214/11-PS183. -/
public theorem girko_hermitization {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (hz : (A - z • 1).det ≠ 0) :
    logarithmicPotential (empiricalEigenvalueMeasure A) z
      = ↑(-((N : ℝ)⁻¹ * Real.log ‖(A - z • 1).det‖)) ∧
    (-(∫ x, Real.log x ∂(empiricalSingularValueMeasure A z)) : ℝ)
      = -((N : ℝ)⁻¹ * Real.log ‖(A - z • 1).det‖) :=
  ⟨potential_eq_log_det A z hz, congrArg Neg.neg (log_singular_values (A - z • 1) hz)⟩

end WantedExt.Probability.GirkoHermitization
