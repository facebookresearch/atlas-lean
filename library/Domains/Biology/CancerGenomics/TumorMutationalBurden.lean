/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

import MathlibExt.Probability.Distributions.BinomialMoments

/-!
# Binomial sampling error of panel-based tumor mutational burden

Chalmers et al. (2017, Methods, "Tumor mutational burden") define tumor mutational burden (TMB) as
the number of somatic, coding, base substitution and indel mutations per megabase of genome
examined, and compute it by dividing the number of mutations counted by the size of the coding
region of the targeted territory. For a downsampling analysis they simulate the observed number of
mutations per megabase 1000 times using the binomial distribution, at whole-exome TMB of 100, 20
and 10 mutations per megabase and for 0 to 10 Mb of exome sequenced (Methods, "WES analysis of
TCGA data").

The model here takes one binomial trial per coding base examined: a tumor whose true TMB is `τ`
mutations per megabase carries a mutation at each coding base independently with probability
`p = τ / 10⁶`, a panel examines `n = 10⁶ m` bases (`m` megabases), the number of mutations it
counts is `M ~ Bin(n, p)`, and the panel estimate is `τ̂ = M / m`. The binomial mean `n p = τ m`
and variance `n p (1 - p)` give `E[τ̂] = τ`, `Var(τ̂) = τ (1 - τ / 10⁶) / m` and the coefficient
of variation `√Var(τ̂) / τ = √(1 - τ / 10⁶) / √(τ m)`, the last two of which are at most `τ / m`
and `1 / √(τ m)`, respectively.

## Main results

* `binomial_sampling_error`: for `0 < τ ≤ 10⁶`, `m > 0`, `n = 10⁶ m` and a count `M` with
  `P(M = k) = binomPmf n (τ / 10⁶) k` for every `k`: `E[M] = τ m`, `E[τ̂] = τ`,
  `Var(τ̂) = τ (1 - τ / 10⁶) / m`, `√Var(τ̂) / τ = √(1 - τ / 10⁶) / √(τ m)`,
  `Var(τ̂) ≤ τ / m` and `√Var(τ̂) / τ ≤ 1 / √(τ m)`.

## References

* [Z. R. Chalmers et al., *Analysis of 100,000 human cancer genomes reveals the landscape of tumor
  mutational burden* (Methods, "WES analysis of TCGA data" and "Tumor mutational
  burden")][chalmers2017tmb]
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Domains.Biology.CancerGenomics.TumorMutationalBurden

open MathlibExt.Biology.CancerGenomics.DetectionPower

/-- **Binomial sampling error of panel-based tumor mutational burden.** Chalmers et al. (2017,
Methods, "WES analysis of TCGA data") simulate, using the binomial distribution, the number of
mutations per megabase observed when 0 to 10 Mb of exome are sequenced; the model here takes one
binomial trial per base examined. Let `τ`, with `0 < τ ≤ 10⁶`, be a tumor's true mutational burden
in mutations per megabase, and let a panel examine `n = 10⁶ m` bases, `m > 0` megabases. Let the
mutation count `M` be a measurable `ℕ`-valued random variable on a probability space with the
binomial law `Bin(n, τ / 10⁶)`, the law of the number of mutated bases when each of the `n` bases
is mutated independently with probability `τ / 10⁶`: `P(M = k) = binomPmf n (τ / 10⁶) k` for
every `k`. Then the expected count is `E[M] = τ m`, the panel estimate `τ̂ = M / m` is unbiased,
`E[τ̂] = τ`, its variance is `Var(τ̂) = τ (1 - τ / 10⁶) / m`, and its coefficient of variation
is `√Var(τ̂) / τ = √(1 - τ / 10⁶) / √(τ m)`. Moreover `Var(τ̂) ≤ τ / m` and
`√Var(τ̂) / τ ≤ 1 / √(τ m)`.

Source: [Z. R. Chalmers et al., *Analysis of 100,000 human cancer genomes reveals the landscape
of tumor mutational burden* (Methods, "Tumor mutational burden", for TMB as counted coding
mutations per megabase of coding territory examined; Methods, "WES analysis of TCGA data", for the
binomial simulation of the observed number of mutations per megabase)][chalmers2017tmb]; the
one-trial-per-base model and the moment formulas are derived here. -/
theorem binomial_sampling_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℕ} (hM : Measurable M) {τ m : ℝ} {n : ℕ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 10 ^ 6) (hm : 0 < m) (hn : (n : ℝ) = 10 ^ 6 * m)
    (hlaw : ∀ k, P.real {ω | M ω = k} = binomPmf n (τ / 10 ^ 6) k) :
    ∫ ω, (M ω : ℝ) ∂P = τ * m ∧
      ∫ ω, (M ω : ℝ) / m ∂P = τ ∧
      Var[fun ω ↦ (M ω : ℝ) / m; P] = τ * (1 - τ / 10 ^ 6) / m ∧
      √(Var[fun ω ↦ (M ω : ℝ) / m; P]) / τ = √(1 - τ / 10 ^ 6) / √(τ * m) ∧
      Var[fun ω ↦ (M ω : ℝ) / m; P] ≤ τ / m ∧
      √(Var[fun ω ↦ (M ω : ℝ) / m; P]) / τ ≤ 1 / √(τ * m) := by
  -- The success probability `τ / 10⁶` as a point of `[0, 1]`.
  let p : I := ⟨τ / 10 ^ 6, by positivity, (div_le_one (by positivity)).2 hτ₁⟩
  have hp : (p : ℝ) = τ / 10 ^ 6 := rfl
  -- The law of `M` is `Bin(n, p)`, so the real count has law `Bin(ℝ, n, p)`.
  have hmap : P.map M = Bin(n, p) := by
    refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
    rw [map_measureReal_apply hM (measurableSet_singleton k), binomial_real_singleton]
    exact hlaw k
  have hX : HasLaw (fun ω ↦ (M ω : ℝ)) Bin(ℝ, n, p) P :=
    (hasLaw_map (by fun_prop)).fun_comp ⟨hM.aemeasurable, hmap⟩
  -- `E[M] = n p = τ m` and `Var M = n p (1 - p) = τ m (1 - τ / 10⁶)`.
  have hmean : ∫ ω, (M ω : ℝ) ∂P = τ * m := by
    rw [integral_of_hasLaw_binomial hX, hp, hn]
    field_simp
  have hvarM : Var[fun ω ↦ (M ω : ℝ); P] = τ * m * (1 - τ / 10 ^ 6) := by
    rw [hX.variance_eq, variance_id_map_cast_binomial, hp, hn]
    field_simp
  have hvar : Var[fun ω ↦ (M ω : ℝ) / m; P] = τ * (1 - τ / 10 ^ 6) / m := by
    simp_rw [div_eq_mul_inv _ m]
    rw [variance_mul_const, hvarM]
    field_simp
  have hcv : √(Var[fun ω ↦ (M ω : ℝ) / m; P]) / τ = √(1 - τ / 10 ^ 6) / √(τ * m) := by
    have h : τ * (1 - τ / 10 ^ 6) / m = τ ^ 2 * ((1 - τ / 10 ^ 6) / (τ * m)) := by
      field_simp
    rw [hvar, h, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le,
      Real.sqrt_div' _ (by positivity)]
    field_simp
  refine ⟨hmean, ?_, hvar, hcv, ?_, ?_⟩
  · rw [integral_div, hmean]
    field_simp
  · rw [hvar]
    gcongr
    exact mul_le_of_le_one_right hτ.le (by linarith [show 0 ≤ τ / 10 ^ 6 by positivity])
  · rw [hcv]
    gcongr
    exact Real.sqrt_le_one.2 (by linarith [show 0 ≤ τ / 10 ^ 6 by positivity])

end Domains.Biology.CancerGenomics.TumorMutationalBurden
