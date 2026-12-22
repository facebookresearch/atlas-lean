/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.LogNormalDispersionShrinkage
import MathlibExt.Probability.Statistics.TwoGroupsTesting

/-!
# Tests for log-normal shrinkage of negative binomial dispersion

Concrete values of the dispersion form of the negative binomial law, its departure from the
Poisson variance, the plug-in means with and without normalizing factors, the all-zero case where
the estimate is the prior mode `exp (m₀ - τ²)` and not the median `exp m₀`, existence of the
estimate on nonzero data, the floor of `τ̂²`, the Wald variance with and without normalization,
the division convention of the Wald statistic, and the reuse of the local false discovery rate.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace DomainsTest.Biology.Omics.LogNormalDispersionShrinkage

open Domains.Biology.Omics.LogNormalDispersionShrinkage

/-! ### The dispersion form -/

/-- Dispersion `1`, mean `1`: `P(Y = 1) = Γ(2) / (Γ(1) 1!) · (1/2) · (1/2) = 1/4`. -/
example : negBinomialReal (1 : ℝ)⁻¹ 1 1 = 1 / 4 := by
  have h2 : Real.Gamma 2 = 1 := by simp
  rw [negBinomialReal_inv_eq_gamma one_pos zero_le_one]
  norm_num [h2]

/-- Dispersion `1`, mean `1`: `P(Y = 0) = 1/2`. -/
example : negBinomialReal (1 : ℝ)⁻¹ 1 0 = 1 / 2 := by
  rw [negBinomialReal_inv_eq_gamma one_pos zero_le_one]
  norm_num

/-- Dispersion `1/2`, mean `2`: the existing `variance_negBinomial` at size `(1/2)⁻¹` gives
`2 + 4 / 2 = 4`, twice the Poisson variance `2`. -/
example : ∑' k : ℕ, (k : ℝ) ^ 2 * negBinomialReal (1 / 2 : ℝ)⁻¹ 2 k -
    (∑' k : ℕ, (k : ℝ) * negBinomialReal (1 / 2 : ℝ)⁻¹ 2 k) ^ 2 = 4 := by
  rw [variance_negBinomial (by norm_num) (by norm_num)]
  norm_num

/-- The Gamma law with mean `3` and dispersion `1/4` is `gammaMeasureOfMoments 3 (1/4 · 3²)`;
its variance over squared mean is `1/4`. -/
example : variance id (gammaMeasureOfMoments 3 (1 / 4 * 3 ^ 2)) /
    (∫ x, x ∂gammaMeasureOfMoments 3 (1 / 4 * 3 ^ 2)) ^ 2 = 1 / 4 := by
  rw [variance_id_gammaMeasureOfMoments (by norm_num) (by norm_num),
    integral_id_gammaMeasureOfMoments (by norm_num) (by norm_num)]
  norm_num

/-- Exposure `2` doubles the marginal mean: Gamma mean `3`, dispersion `1/4`, `NB(4, 6)`. -/
example (y : ℕ) :
    ∫ r, MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik 2 y r
        ∂gammaMeasureOfMoments 3 (1 / 4 * 3 ^ 2) = negBinomialReal (1 / 4 : ℝ)⁻¹ 6 y := by
  rw [integral_poissonExposureLik_gammaMeasureOfMoments (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- `E[countZ 2 Y] = μ² (φ + 1)` for `Y ~ NB(4, 3 · 2)`: mean `3`, exposure `2`, dispersion
`1/4` give `45/4`. -/
example : HasSum (fun m : ℕ => countZ 2 m * negBinomialReal (1 / 4 : ℝ)⁻¹ (3 * 2) m)
    (45 / 4) := by
  have h := hasSum_countZ (φ := 1 / 4) (μ := 3) (s := 2) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

/-- `countZ` is `(m² - m) / s²`: `countZ 2 3 = 6 / 4`; and `0` at `s = 0`. -/
example : countZ 2 3 = 3 / 2 ∧ countZ 0 3 = 0 := by
  constructor <;> norm_num [countZ]

/-- `crudeZ` applies `countZ` to each count and factor. -/
example : crudeZ ![1, 3] ![1, 2] 1 = 3 / 2 := by
  norm_num [crudeZ, countZ]

/-! ### The posterior kernel -/

/-- The constant of Eq. (4.1) cancels from comparisons of two dispersions. -/
example {m₀ : ℝ} {τ2 : ℝ≥0} (hτ : τ2 ≠ 0) {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) :
    logPosteriorKernel m₀ τ2 y ν φ - logPosteriorKernel m₀ τ2 y ν ψ =
      dispersionObjective m₀ τ2 y ν φ - dispersionObjective m₀ τ2 y ν ψ := by
  have h0 : ∀ i, 0 ≤ ν i := fun i => (hν i).le
  have h1 : ∀ i, ν i = 0 → y i = 0 := fun i h => absurd h (hν i).ne'
  rw [logPosteriorKernel_eq hτ h0 h1 hφ, logPosteriorKernel_eq hτ h0 h1 hψ]
  ring

/-- **`log 0 = 0`, not `-∞`.** At `φ ≤ 0` the prior density is `0`, so the kernel is `0`. -/
example (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin 2 → ℕ) (ν : Fin 2 → ℝ) :
    logPosteriorKernel m₀ τ2 y ν (-1) = 0 := by
  rw [logPosteriorKernel, logNormalPDFReal_of_nonpos m₀ τ2 (by norm_num), mul_zero, log_zero]

/-- At `τ² = 0` the prior density is identically `0`, so the kernel is `0`. -/
example (m₀ φ : ℝ) (y : Fin 2 → ℕ) (ν : Fin 2 → ℝ) : logPosteriorKernel m₀ 0 y ν φ = 0 := by
  have : logNormalPDFReal m₀ 0 φ = 0 := by
    unfold logNormalPDFReal
    split_ifs <;> simp
  rw [logPosteriorKernel, this, mul_zero, log_zero]

/-- A mean `ν = 0` with a positive count gives likelihood `0`, hence kernel `0`. -/
example (m₀ φ : ℝ) (τ2 : ℝ≥0) : logPosteriorKernel m₀ τ2 ![1] ![0] φ = 0 := by
  have : nbLikelihood ![1] ![0] φ = 0 := by
    simp [nbLikelihood, negBinomialReal]
  rw [logPosteriorKernel, this, zero_mul, log_zero]

/-- The likelihood is a probability product: positive and at most `1` for `φ = 1`, means `2, 1`. -/
example : 0 < nbLikelihood ![3, 0] ![2, 1] 1 ∧ nbLikelihood ![3, 0] ![2, 1] 1 ≤ 1 :=
  ⟨nbLikelihood_pos (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two]) one_pos,
    nbLikelihood_le_one (by simp [Fin.forall_fin_two]) one_pos⟩

/-- At `τ² = 0` the convention `x / 0 = 0` drops the quadratic penalty from the objective. -/
example (m₀ φ : ℝ) : dispersionObjective m₀ 0 (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 φ = -log φ := by
  simp [dispersionObjective]

/-- With no samples the objective is the log-normal log-density up to a constant: the
`-log φ` term is present. -/
example (m₀ : ℝ) (τ2 : ℝ≥0) (φ : ℝ) :
    dispersionObjective m₀ τ2 (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 φ =
      -(log φ - m₀) ^ 2 / (2 * τ2) - log φ := by
  simp [dispersionObjective, neg_div]

/-! ### Plug-in means -/

/-- One group, counts `2, 4`, normalizing factors `1, 2`: `μ̂ = (2/1 + 4/2) / 2 = 2`. -/
example : groupMeanHat ![2, 4] ![1, 2] (fun _ : Fin 2 => ()) () = 2 := by
  simp [groupMeanHat, groupSize, Fin.sum_univ_two]
  norm_num

/-- Then `ν̂₂ = 2 · 2 = 4`. -/
example : nuHat ![2, 4] ![1, 2] (fun _ : Fin 2 => ()) 1 = 4 := by
  simp [nuHat, groupMeanHat, groupSize, Fin.sum_univ_two]
  norm_num

example (y : Fin 3 → ℕ) (h : nuHat y (fun _ => 1) (fun _ => ()) 2 = 0) : y 2 = 0 :=
  nuHat_eq_zero_imp y (fun _ => one_pos) _ 2 h

/-- An empty group has plug-in mean `0` (`x / 0 = 0`). -/
example (y : Fin 2 → ℕ) (s : Fin 2 → ℝ) : groupMeanHat y s (fun _ => false) true = 0 := by
  simp [groupMeanHat, groupSize]

/-! ### The estimate -/

/-- All counts zero, `m₀ = 0`, `τ² = 1`: the estimate is `exp (-1)`. -/
example : IsDispersionShrinkageEstimate 0 1 (fun _ : Fin 3 => 0) (fun _ => 0) (exp (-1)) := by
  rw [isDispersionShrinkageEstimate_zero_iff one_ne_zero (fun _ => rfl) (fun _ => rfl)]
  norm_num

/-- **Jacobian check.** In the same case the prior median `exp 0 = 1` is not the estimate:
dropping the log-Jacobian term would wrongly give it. -/
example : ¬ IsDispersionShrinkageEstimate 0 1 (fun _ : Fin 3 => 0) (fun _ => 0) 1 := by
  rw [isDispersionShrinkageEstimate_zero_iff one_ne_zero (fun _ => rfl) (fun _ => rfl)]
  intro h
  have : exp (0 - ((1 : ℝ≥0) : ℝ)) < 1 := by norm_num
  linarith

/-- The plug-in means of all-zero counts are zero, so the estimate is again the prior mode. -/
example (s : Fin 4 → ℝ) (k : Fin 4 → Bool) (m₀ : ℝ) {τ2 : ℝ≥0} (hτ : τ2 ≠ 0) :
    IsDispersionShrinkageEstimate m₀ τ2 (fun _ => 0) (nuHat (fun _ => 0) s k) (exp (m₀ - τ2)) :=
  (isDispersionShrinkageEstimate_zero_iff hτ (fun _ => rfl)
    (nuHat_of_zero (fun _ => rfl) s k)).2 rfl

/-- A nonpositive dispersion is never an estimate. -/
example (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin 2 → ℕ) (ν : Fin 2 → ℝ) :
    ¬ IsDispersionShrinkageEstimate m₀ τ2 y ν 0 := fun h => lt_irrefl _ h.1

/-- Nonzero data: counts `3, 0` with plug-in means from normalizing factors `1, 2` in one group
have an estimate. -/
example : ∃ φ, IsDispersionShrinkageEstimate (-1.72) 1 ![3, 0]
    (nuHat ![3, 0] ![1, 2] fun _ => ()) φ :=
  exists_isDispersionShrinkageEstimate _ one_ne_zero
    (fun i => mul_nonneg (groupMeanHat_nonneg _ (by simp [Fin.forall_fin_two]) _ _)
      (by fin_cases i <;> norm_num))
    (nuHat_eq_zero_imp _ (by simp [Fin.forall_fin_two]) _)

/-- The estimate is a mode of likelihood times prior density. -/
example {m₀ : ℝ} {τ2 : ℝ≥0} (hτ : τ2 ≠ 0) {y : Fin 2 → ℕ} {ν : Fin 2 → ℝ} (hν : ∀ i, 0 < ν i)
    {φ : ℝ} (h : IsDispersionShrinkageEstimate m₀ τ2 y ν φ) (ψ : ℝ) :
    nbLikelihood y ν ψ * logNormalPDFReal m₀ τ2 ψ ≤
      nbLikelihood y ν φ * logNormalPDFReal m₀ τ2 φ :=
  ((isDispersionShrinkageEstimate_iff_posterior_mode hτ (fun i => (hν i).le)
    (fun i h => absurd h (hν i).ne')).1 h).2 ψ

/-! ### Hyperparameters -/

/-- The floor is active: `(1.349 / 1.349)² - 2 < 0.01`, so `τ̂² = 0.01`. -/
example : tauSqHat 1.349 2 0.01 = 0.01 := by
  norm_num [tauSqHat]

/-- The floor is inactive: `(2.698 / 1.349)² - 1 = 3`. -/
example : tauSqHat 2.698 1 0.01 = 3 := by
  norm_num [tauSqHat]

/-- With the source's floor `c₀ = 0.01`, `τ̂²` is a nonzero prior variance in `ℝ≥0`, so the
existence theorem applies with it. -/
example (iqr Sbar2 m₀ : ℝ) (y : Fin 2 → ℕ) (ν : Fin 2 → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hy : ∀ i, ν i = 0 → y i = 0) :
    ∃ φ, IsDispersionShrinkageEstimate m₀ (tauSqHat iqr Sbar2 0.01).toNNReal y ν φ :=
  exists_isDispersionShrinkageEstimate m₀ (tauSqHat_toNNReal iqr Sbar2 (by norm_num)).1 hν hy

/-- The population moment equation: groups `false, false, true` with true means `1` and `2`,
factors `1, 2, 1`, dispersion `0.3`. -/
example :
    let k : Fin 3 → Bool := ![false, false, true]
    let μ : Bool → ℝ := fun c => if c then 2 else 1
    let s : Fin 3 → ℝ := ![1, 2, 1]
    (∑ i, ∑' m : ℕ, countZ (s i) m * negBinomialReal (0.3 : ℝ)⁻¹ (μ (k i) * s i) m) /
      (∑ i, μ (k i) ^ 2) - 1 = 0.3 := by
  intro k μ s
  have hs : ∀ i, 0 < s i := by
    intro i
    fin_cases i <;> simp [s]
  have hμ : ∀ c, 0 ≤ μ c := by
    intro c
    cases c <;> simp [μ]
  have hden : ∑ i, μ (k i) ^ 2 ≠ 0 := by
    simp [k, μ, Fin.sum_univ_three]
    norm_num
  exact crudeDispersion_population_moment k μ hs hμ (by norm_num) hden

/-- All plug-in means zero: `crudeDispersion = 0 / 0 - 1 = -1`. -/
example (s : Fin 3 → ℝ) (k : Fin 3 → Bool) : crudeDispersion (fun _ => 0) s k = -1 := by
  simp [crudeDispersion, crudeZ, countZ, groupMeanHat]

/-- The crude dispersion of counts `1, 3` in one group with unit factors:
`z = (0, 6)`, `μ̂ = 2`, `φ̂ = 6 / 8 - 1 = -1/4`, a negative value whose logarithm is undefined. -/
example : crudeDispersion ![1, 3] ![1, 1] (fun _ : Fin 2 => ()) = -1 / 4 := by
  simp [crudeDispersion, crudeZ, countZ, groupMeanHat, groupSize, Fin.sum_univ_two]
  norm_num

/-! ### The Wald statistic -/

/-- Unit factors, `n = 4`, `μ̂ = 2`, `φ̃ = 1/2`: `σ̂² = (2 + (1/2) · 4) / 4 = 1`. -/
example : waldVarHat (fun _ : Fin 4 => (1 : ℝ)) (fun _ => ()) () 2 (1 / 2) = 1 := by
  rw [waldVarHat_of_unit _ _ (fun _ => rfl) (by simp [groupSize])]
  simp [groupSize]
  norm_num

/-- Factors `1, 2`, `μ̂ = 2`, `φ̃ = 1/2`: `σ̂² = (2 (1 + 1/2) + 2 · 4 · 1/2) / 4 = 7/4`, not the
unit-factor value `(2 + 2) / 2 = 2`. -/
example : waldVarHat ![1, 2] (fun _ : Fin 2 => ()) () 2 (1 / 2) = 7 / 4 := by
  simp [waldVarHat, groupSize, Fin.sum_univ_two]
  norm_num

/-- An empty group has plug-in Wald variance `0` (`x / 0 = 0`). -/
example (s : Fin 2 → ℝ) (μ φ : ℝ) : waldVarHat s (fun _ => false) true μ φ = 0 := by
  simp [waldVarHat, groupSize]

/-- The identity with the negative binomial variance formula at factors `1, 2`. -/
example : waldVarHat ![1, 2] (fun _ : Fin 2 => ()) () 2 (1 / 2) =
    (∑ j with (fun _ : Fin 2 => ()) j = (), (∑' m : ℕ, (m : ℝ) ^ 2 *
      negBinomialReal (1 / 2 : ℝ)⁻¹ (2 * (![1, 2] : Fin 2 → ℝ) j) m -
      (∑' m : ℕ, (m : ℝ) * negBinomialReal (1 / 2 : ℝ)⁻¹ (2 * (![1, 2] : Fin 2 → ℝ) j) m) ^ 2) /
        (![1, 2] : Fin 2 → ℝ) j ^ 2) / (groupSize (fun _ : Fin 2 => ()) () : ℝ) ^ 2 :=
  waldVarHat_eq_sum_variance _ _ (by simp [Fin.forall_fin_two]) (by norm_num) (by norm_num)

/-- Equal group means give `t = 0`. -/
example (μ v₁ v₂ : ℝ) : waldStat μ μ v₁ v₂ = 0 := by simp [waldStat]

/-- Swapping the groups flips the sign. -/
example : waldStat 3 1 1 3 = -waldStat 1 3 3 1 := waldStat_swap 1 3 3 1

/-- With zero variances the source's ratio is undefined; Lean's division by zero gives `t = 0`
even for unequal means. -/
example : waldStat 1 0 0 0 = 0 := by simp [waldStat]

/-- A negative variance sum also gives `t = 0`, as `√x = 0` for `x ≤ 0`. -/
example : waldStat 1 0 (-1) 0 = 0 := by
  rw [waldStat, Real.sqrt_eq_zero'.2 (by norm_num), div_zero]

/-- The local false discovery rate of a Wald statistic under any two-groups model lies in
`[0, 1]`. -/
example (M : MathlibExt.Probability.Statistics.TwoGroupsTesting.TwoGroupsModel)
    (μ₁ μ₂ v₁ v₂ : ℝ) :
    0 ≤ M.localFdr (waldStat μ₁ μ₂ v₁ v₂) ∧ M.localFdr (waldStat μ₁ μ₂ v₁ v₂) ≤ 1 :=
  ⟨M.localFdr_nonneg _, M.localFdr_le_one _⟩

/-! ### Axioms -/

#print axioms integral_poissonExposureLik_gammaMeasureOfMoments
#print axioms logPosteriorKernel_eq
#print axioms unnormalizedPosterior_eq_withDensity
#print axioms isDispersionShrinkageEstimate_iff_posterior_mode
#print axioms exists_isDispersionShrinkageEstimate
#print axioms isDispersionShrinkageEstimate_zero_iff
#print axioms nuHat_eq_zero_imp
#print axioms hasSum_countZ
#print axioms crudeDispersion_population_moment
#print axioms waldVarHat_eq_sum_variance
#print axioms waldVarHat_of_unit
#print axioms waldStat_swap
#print axioms tauSqHat_toNNReal
#print axioms negBinomialReal_inv_eq_gamma
#print axioms log_negBinomialReal_inv
#print axioms negBinomialReal_pos_of_imp
#print axioms hasSum_sq_sub_mul_negBinomialReal

end DomainsTest.Biology.Omics.LogNormalDispersionShrinkage
