/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.DerSimonianLaird
import Mathlib.Algebra.BigOperators.Fin

/-!
# DerSimonian–Laird random-effects association test

For `k ≥ 2` observed study estimates with known positive sampling variances, test a zero common
mean in the random-effects model by plugging the DerSimonian–Laird estimate of the between-study
variance into the inverse-total-variance weights. The statistic uses the resulting plug-in
variance and is referred to the one-degree-of-freedom chi-square law. This is a reference law,
not a claim about the exact distribution with estimated heterogeneity.

## References

* Reedik Mägi and Andrew P Morris, *GWAMA: software for genome-wide association meta-analysis*,
  BMC Bioinformatics 11 (2010), 288, Implementation, “Random effects meta-analysis”.
  https://doi.org/10.1186/1471-2105-11-288
* Buhm Han and Eleazar Eskin, *Random-Effects Model Aimed at Discovering Associations in
  Meta-Analysis of Genome-wide Association Studies*, American Journal of Human Genetics 88
  (2011), 586–598, “RE Approach”, equation (4) and its two-sided p-value.
  https://doi.org/10.1016/j.ajhg.2011.04.014
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MetaAnalysis

open ProbabilityTheory
open WantedExt.Probability.Statistics.DerSimonianLairdWanted
open scoped ENNReal

variable {k : ℕ}

/-- **DerSimonian–Laird random-effects association test.** For `k ≥ 2` observed effects `y_i`
with known sampling variances `v_i > 0` (at one marker in the `RandomEffectsModel`
`y_i = β + δ_i + e_i`), put `τ̂² = dlEstimator v y`, the moment estimate truncated at zero.
Use `w_i* = (v_i + τ̂²)⁻¹` and let `β̂* = pooledEstimate v τ̂² y`, the average with weights
proportional to `w_i*`. The conventional plug-in test of `β = 0` returns the statistic
`T* = (β̂*)² ∑ᵢ w_i*` and the reference p-value `P(χ²₁ > T*)`, treating `(∑ᵢ w_i*)⁻¹` as a
known variance for `β̂*`. This is an observed-data rule, not a claim of exact chi-square
calibration when `τ̂²` is estimated.

Sources: Reedik Mägi and Andrew P Morris, *GWAMA: software for genome-wide association
meta-analysis*, Implementation, “Random effects meta-analysis”; Buhm Han and Eleazar Eskin,
“RE Approach”, equation (4) (the statistic here is its square). -/
noncomputable def dlAssociation (v y : Fin k → ℝ) (_hk : 2 ≤ k) (_hv : ∀ i, 0 < v i) :
    ℝ × ℝ≥0∞ :=
  let τ := dlEstimator v y
  let T := (pooledEstimate v τ y) ^ 2 * ∑ i, (v i + τ)⁻¹
  (T, chiSquareSurvival 1 T)

/-- **Weighted-sum form of the association statistic.** For at least two studies with positive
sampling variances, the statistic is the square of the unnormalized weighted sum of effects
divided by the total inverse-variance weight, using `v_i + τ̂²` as the study variances. -/
theorem dlAssociation_fst_eq (v y : Fin k → ℝ) (hk : 2 ≤ k) (hv : ∀ i, 0 < v i) :
    (dlAssociation v y hk hv).1 =
      (∑ i, (v i + dlEstimator v y)⁻¹ * y i) ^ 2 / ∑ i, (v i + dlEstimator v y)⁻¹ := by
  simp only [dlAssociation, pooledEstimate, sum_inverseVarianceWeights_mul]
  generalize (∑ i, (v i + dlEstimator v y)⁻¹) = W
  by_cases hW : W = 0
  · simp [hW]
  · field_simp

/-- **Two-study DerSimonian–Laird estimator.** For two effects `y₀, y₁` with positive
sampling variances `v₀, v₁`, the between-study variance estimate is half the difference
between `(y₀ - y₁)²` and `v₀ + v₁`, truncated below at zero. -/
theorem dlEstimator_fin_two (v y : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) :
    dlEstimator v y = max 0 (((y 0 - y 1) ^ 2 - (v 0 + v 1)) / 2) := by
  have h₀ := (hv 0).ne'
  have h₁ := (hv 1).ne'
  have hsum := (add_pos (hv 0) (hv 1)).ne'
  have hprec : (v 0)⁻¹ + (v 1)⁻¹ = (v 0 + v 1) / (v 0 * v 1) := by
    field_simp [h₀, h₁]
    ring
  have hQ : cochranQ v y = (y 0 - y 1) ^ 2 / (v 0 + v 1) := by
    rw [cochranQ_eq_sum_sq_sub hv (y 1)]
    simp only [Fin.sum_univ_two, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      add_zero, hprec]
    field_simp [h₀, h₁, hsum]
    ring
  have hscale : weightScale v = 2 / (v 0 + v 1) := by
    simp only [weightScale, Fin.sum_univ_two, hprec]
    field_simp [h₀, h₁, hsum]
    ring
  rw [dlEstimator, momentEstimator, hQ, hscale]
  congr 1
  norm_num
  field_simp [hsum]

/-- **Two-study association statistic.** For two effects `y₀, y₁` with positive sampling
variances `v₀, v₁`, put `τ = max 0 (((y₀ - y₁)² - (v₀ + v₁)) / 2)`. The statistic is the
square of `y₀ / (v₀ + τ) + y₁ / (v₁ + τ)` divided by `(v₀ + τ)⁻¹ + (v₁ + τ)⁻¹`.
The estimate used here is evaluated in `dlEstimator_fin_two`. -/
theorem dlAssociation_fst_fin_two (v y : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) :
    (dlAssociation v y le_rfl hv).1 =
      let τ := max 0 (((y 0 - y 1) ^ 2 - (v 0 + v 1)) / 2)
      (y 0 / (v 0 + τ) + y 1 / (v 1 + τ)) ^ 2 / ((v 0 + τ)⁻¹ + (v 1 + τ)⁻¹) := by
  rw [dlAssociation_fst_eq, dlEstimator_fin_two v y hv]
  simp only [Fin.sum_univ_two, div_eq_inv_mul]

/-- **Comparison with fixed effects for equal sampling variances.** For at least two studies
with the same positive sampling variance, the random-effects statistic is at most the square
of the fixed-effect pooled mean times the total fixed-effect inverse-variance weight. Both
means are the arithmetic mean by `equal_variances`, and adding the nonnegative heterogeneity
estimate cannot increase the total inverse-variance weight. -/
theorem dlAssociation_fst_le_of_constant_variance (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s)
    (y : Fin k → ℝ) :
    (dlAssociation (fun _ => s) y hk (fun _ => hs)).1 ≤
      (∑ i, inverseVarianceWeights (fun _ : Fin k => s) i * y i) ^ 2 * ∑ _ : Fin k, s⁻¹ := by
  let v : Fin k → ℝ := fun _ => s
  let τ := dlEstimator v y
  have hτ : 0 ≤ τ := le_max_left _ _
  have hmean := (equal_variances hk s hs y τ hτ).2.1
  have hfixed : (∑ i, inverseVarianceWeights v i * y i) = (∑ i, y i) / k := by
    simpa only [pooledEstimate, add_zero] using (equal_variances hk s hs y 0 le_rfl).2.1
  change (pooledEstimate v τ y) ^ 2 * (∑ _ : Fin k, (s + τ)⁻¹) ≤
    (∑ i, inverseVarianceWeights v i * y i) ^ 2 * ∑ _ : Fin k, s⁻¹
  rw [hmean, hfixed]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => (inv_le_inv₀ (add_pos_of_pos_of_nonneg hs hτ) hs).2
      (le_add_of_nonneg_right hτ)) (sq_nonneg _)

/-- **Normal-tail form of the reference p-value.** For at least two studies with positive
sampling variances, the reference p-value is the standard normal probability that a squared
standard normal exceeds the observed statistic. The normal law here is only the reference law. -/
theorem dlAssociation_snd_eq_gaussianReal (v y : Fin k → ℝ) (hk : 2 ≤ k)
    (hv : ∀ i, 0 < v i) :
    (dlAssociation v y hk hv).2 = gaussianReal 0 1 {x | (dlAssociation v y hk hv).1 < x ^ 2} :=
  (gaussianReal_sq_preimage_Ioi_eq_chiSquareSurvival _).symm

end MathlibExt.Probability.Statistics.MetaAnalysis
