/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.IsotropicConstant
public import MathlibExt.Probability.Geometry.LogConcaveUniform
public import Mathlib.Tactic.FieldSimp

/-!
# Normalized convex-body laws and their entropy

Source: `constants/20b.md` and Klartag--Lehec, arXiv:2412.15044v1,
Introduction: λ_K is actual normalized volume and Ent(λ_K)=log Vol(K).
-/

@[expose] public section

namespace MathlibExt.Probability.IsotropicConstant

open MeasureTheory
open scoped ENNReal

theorem bodyVolume_ne_top {n : ℕ} (K : FullDimensionalBody n) :
    volume (K.body : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
  K.body.isCompact.measure_ne_top

/-- **Uniform density of a convex body.** Let $n \ge 1$ and let $K \subseteq \mathbb{R}^n$ be a
full-dimensional convex body, so that its Lebesgue measure $\mathrm{Vol}(K)$ is finite and
positive. The uniform density of $K$ is the function $f_K \colon \mathbb{R}^n \to \mathbb{R}$ equal
to $1/\mathrm{Vol}(K)$ on $K$ and to $0$ outside $K$. -/
noncomputable def bodyDensity {n : ℕ} (K : FullDimensionalBody n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  (K.body : Set (EuclideanSpace ℝ (Fin n))).indicator
    (fun _ => (volume (K.body : Set (EuclideanSpace ℝ (Fin n))))⁻¹.toReal)

theorem bodyDensity_logConcave {n : ℕ} (K : FullDimensionalBody n) :
    ThinShell.IsLogConcaveDensity (bodyDensity K) := by
  apply ThinShell.isLogConcaveDensity_indicator_const K.body.convex K.body.isCompact.measurableSet
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (bodyVolume_ne_top K))
    (ENNReal.inv_ne_top.mpr
      (Measure.measure_pos_of_nonempty_interior volume K.interior_nonempty).ne')

theorem bodyLaw_probability {n : ℕ} (K : FullDimensionalBody n) :
    IsProbabilityMeasure (bodyLaw K) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (Measure.measure_pos_of_nonempty_interior volume K.interior_nonempty).ne'
    (bodyVolume_ne_top K)

theorem bodyLaw_eq_withDensity {n : ℕ} (K : FullDimensionalBody n) :
    bodyLaw K = volume.withDensity (fun x => ENNReal.ofReal (bodyDensity K x)) :=
  ThinShell.cond_eq_withDensity_indicator volume K.body.isCompact.measurableSet
    (Measure.measure_pos_of_nonempty_interior volume K.interior_nonempty).ne'

/-- Every continuous real function on $\mathbb{R}^n$ is integrable under the uniform law of a
full-dimensional convex body $K$, since $K$ is compact. -/
private theorem bodyLaw_integrable_of_continuous {n : ℕ} (K : FullDimensionalBody n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) : Integrable f (bodyLaw K) := by
  simpa only [bodyLaw, ProbabilityTheory.cond, Measure.restrict_apply_univ] using
    Integrable.to_average (hf.continuousOn.integrableOn_compact (μ := volume) K.body.isCompact)

theorem bodyLaw_integrable_coord {n : ℕ} (K : FullDimensionalBody n) (i : Fin n) :
    Integrable (fun x => x i) (bodyLaw K) := bodyLaw_integrable_of_continuous K (by fun_prop)

theorem bodyLaw_integrable_coord_mul {n : ℕ} (K : FullDimensionalBody n) (i j : Fin n) :
    Integrable (fun x => x i * x j) (bodyLaw K) := bodyLaw_integrable_of_continuous K (by fun_prop)

theorem bodyDensity_mul_log {n : ℕ} (K : FullDimensionalBody n) :
    (fun x => bodyDensity K x * Real.log (bodyDensity K x)) =
      (K.body : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun _ => (volume (K.body : Set (EuclideanSpace ℝ (Fin n))))⁻¹.toReal *
          Real.log (volume (K.body : Set (EuclideanSpace ℝ (Fin n))))⁻¹.toReal) := by
  classical
  funext x
  by_cases hx : x ∈ (K.body : Set (EuclideanSpace ℝ (Fin n))) <;> simp [bodyDensity, hx]

theorem bodyDensity_entropy_integrable {n : ℕ} (K : FullDimensionalBody n) :
    Integrable (fun x => bodyDensity K x * Real.log (bodyDensity K x)) volume := by
  rw [bodyDensity_mul_log]
  exact (integrable_indicator_iff K.body.isCompact.measurableSet).mpr
    (integrableOn_const (bodyVolume_ne_top K))

/-- **Uniform law of a convex body.** Let $n \ge 1$ and let $K \subseteq \mathbb{R}^n$ be a
full-dimensional convex body of Lebesgue measure $\mathrm{Vol}(K)$. The uniform law of $K$ is the
log-concave law on $\mathbb{R}^n$ whose probability measure is Lebesgue measure restricted to $K$
and divided by $\mathrm{Vol}(K)$, and whose density is the uniform density of $K$. -/
noncomputable def bodyLogConcaveLaw {n : ℕ} (K : FullDimensionalBody n) : LogConcaveLaw n where
  dimension_pos := K.dimension_pos
  law := bodyLaw K
  probability := bodyLaw_probability K
  density := bodyDensity K
  logConcave := bodyDensity_logConcave K
  law_eq := bodyLaw_eq_withDensity K
  moment_one := bodyLaw_integrable_coord K
  moment_two := bodyLaw_integrable_coord_mul K
  entropy_integrable := bodyDensity_entropy_integrable K

/-- **Entropy of the uniform density of a convex body.** Let $n \ge 1$ and let
$K \subseteq \mathbb{R}^n$ be a full-dimensional convex body with Lebesgue measure
$\mathrm{Vol}(K)$ and uniform density $f_K$, equal to $1/\mathrm{Vol}(K)$ on $K$ and to $0$
outside $K$. Then the differential entropy $-\int_{\mathbb{R}^n} f_K(x) \log f_K(x) \, dx$ of
$f_K$ equals $\log \mathrm{Vol}(K)$. -/
theorem bodyDensity_entropy {n : ℕ} (K : FullDimensionalBody n) :
    differentialEntropy (bodyDensity K) =
      Real.log (volume (K.body : Set (EuclideanSpace ℝ (Fin n)))).toReal := by
  have hv : (volume (K.body : Set (EuclideanSpace ℝ (Fin n)))).toReal ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos
      (Measure.measure_pos_of_nonempty_interior volume K.interior_nonempty).ne'
      (bodyVolume_ne_top K))
  rw [differentialEntropy, bodyDensity_mul_log, integral_indicator_const _
    K.body.isCompact.measurableSet]
  simp only [smul_eq_mul, Measure.real, ENNReal.toReal_inv, Real.log_inv]
  field_simp

/-- **The entropy and volume isotropic constants of a convex body agree.** Let $n \ge 1$ and let
$K \subseteq \mathbb{R}^n$ be a full-dimensional convex body of Lebesgue measure
$\mathrm{Vol}(K)$, with uniform probability measure $\lambda_K$, uniform density $f_K$, and
covariance matrix $C_K$ of the coordinates under $\lambda_K$. Then the entropy isotropic constant
of the uniform law of $K$ equals the isotropic constant of $K$, that is,
$\exp\big(\frac{1}{n} \int_{\mathbb{R}^n} f_K(x) \log f_K(x) \, dx\big) (\det C_K)^{1/(2n)} =
\big(\det C_K / \mathrm{Vol}(K)^2\big)^{1/(2n)}$. -/
theorem bodyLogConcaveLaw_isotropicConstant {n : ℕ} (K : FullDimensionalBody n) :
    lawIsotropicConstant (bodyLogConcaveLaw K) = bodyIsotropicConstant K := by
  have hv : 0 < (volume (K.body : Set (EuclideanSpace ℝ (Fin n)))).toReal :=
    ENNReal.toReal_pos
      (Measure.measure_pos_of_nonempty_interior volume K.interior_nonempty).ne'
      (bodyVolume_ne_top K)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast K.dimension_pos.ne'
  have hd : 0 ≤ (covarianceMatrix (bodyLaw K)).det :=
    covarianceMatrix_det_nonneg (bodyLogConcaveLaw K)
  simp only [lawIsotropicConstant, bodyLogConcaveLaw, bodyDensity_entropy,
    bodyIsotropicConstant, Real.rpow_eq_pow]
  rw [Real.div_rpow hd (sq_nonneg _), ← Real.rpow_natCast_mul hv.le]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) by field_simp]
  rw [Real.rpow_def_of_pos hv]
  have he : -Real.log (volume (K.body : Set (EuclideanSpace ℝ (Fin n)))).toReal /
      (n : ℝ) = -(Real.log (volume (K.body : Set (EuclideanSpace ℝ (Fin n)))).toReal *
        (1 / (n : ℝ))) := by ring
  rw [he, Real.exp_neg, div_eq_mul_inv]
  ring

/-- **Body isotropic constants are bounded by the law supremum.** For every $n \in \mathbb{N}$,
the supremum of the isotropic constants of full-dimensional convex bodies in $\mathbb{R}^n$ is at
most the supremum of the entropy isotropic constants of probability laws on $\mathbb{R}^n$ with a
log-concave Lebesgue density $f$ such that every coordinate $x_i$ and every product $x_i x_j$ is
integrable under the law and $f \log f$ is Lebesgue integrable, both suprema taken in
$[0, \infty]$. Both families are defined only for $n \ge 1$, so for $n = 0$ they are empty and
both suprema are $0$. -/
theorem dimensionBodySupremum_le_lawSupremum (n : ℕ) :
    dimensionBodySupremum n ≤ dimensionLawSupremum n := by
  apply iSup_le
  intro K
  rw [← bodyLogConcaveLaw_isotropicConstant K]
  exact le_iSup (fun μ : LogConcaveLaw n => ENNReal.ofReal (lawIsotropicConstant μ))
    (bodyLogConcaveLaw K)

theorem bodySupremum_le_fullDimensionalLawSupremum :
    bodySupremum ≤ fullDimensionalLawSupremum := by
  apply iSup_le
  intro n
  apply iSup_le
  intro hn
  exact (dimensionBodySupremum_le_lawSupremum n).trans
    (dimensionLawSupremum_le_fullSupremum hn)

end MathlibExt.Probability.IsotropicConstant
