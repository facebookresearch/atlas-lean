/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationStationary
public import MathlibExt.Analysis.SpecialFunctions.ConfluentHypergeometric
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sample frequency spectrum of a two-state marker under selection–mutation balance

A biallelic (or two-state epigenetic) marker with states `U` and `M` evolves in a randomly
mating diploid population of effective size `N_e`, with mutation `U → M` at rate `μ` and
`M → U` at rate `ν` per generation and semidominant (genic) selection `s` in favour of `U`
(`s < 0` when `M` is favoured). Write `α = 4 N_e μ`, `β = 4 N_e ν` and `γ = 4 N_e s`. By
Wright (1931) (Charlesworth and Jain 2014, Eq. (1)), the stationary density of the frequency
`x` of `U` is proportional to `e^{γ x} x ^ (β - 1) (1 - x) ^ (α - 1)` on `(0, 1)`; this module
takes that law as the model. The density is the selection–mutation speed density
`selectionMutationSpeedDensity (γ / 2) β α` up to a constant (genic selection `σ = γ / 2`,
mutation parameters `θ₁ = β` towards `U` and `θ₂ = α` away from it, in the conventions of
`Domains/Biology/README.md`, with `s` the per-allele advantage), and its normalizing constant
is the partition function `selectionMutationPartition (γ / 2) β α`.

A sample of `n` chromosomes drawn from a population at frequency `x` carries a binomial
`Bin(n, x)` number of copies of `U` (`binomialKernel n`). Mixing over the stationary law gives
the probability `p_k` that the sample carries exactly `k` copies of `U` (Charlesworth and Jain
2014, Eqs. (16a)–(16d)):

  `p_k = C(n, k) ₁F₁(β + k; α + β + n; γ) (β)_k (α)_{n-k} / (₁F₁(β; α + β; γ) (α + β)_n)`,

for `α, β > 0` and every real `γ`. Muyle, Ross-Ibarra and Seymour (2021, Methods) use it, with
the likelihood `∏ₖ p_k ^ d_k` of independent loci (their Eq. (3)), for gene-body methylation. Since
`p_k = C(n, k) E[x ^ k (1 - x) ^ (n - k)]`, Euler's integral
`∫₀¹ e^{γ x} x ^ (a - 1) (1 - x) ^ (b - 1) dx = B(a, b) ₁F₁(a; a + b; γ)` for `a, b > 0`
(`integral_exp_mul_rpow_mul_one_sub_rpow`) gives the closed form, and Kummer's transformation
(`confluentHypergeometric_eq_exp_mul_neg`) gives the relabeling `U ↔ M`.

## Main definitions

* `selectionMutationStationaryLaw σ θ₁ θ₂`: the law on `(0, 1)` with density
  `selectionMutationSpeedDensity σ θ₁ θ₂ / selectionMutationPartition σ θ₁ θ₂`, a probability
  measure for `θ₁, θ₂ > 0` (`isProbabilityMeasure_selectionMutationStationaryLaw`).
* `selectionMutationSpectrum α β γ n k`: the closed form `p_k` above.

## Main results

* `sampleSpectrum_selectionMutationStationaryLaw`: the probabilities `p_k` (every real `γ`),
  the relabeled spectrum `q_j` counting `M`, the identity `p_k = q_{n-k}`, the likelihood
  `∏ₖ p_k ^ d_k` of independent loci, and the failure of the exchange of `α` and `β` alone.
* `selectionMutationStationaryLaw_zero`, `selectionMutationSpectrum_zero`: for `γ = 0` and
  `α, β > 0` the stationary law is `Beta(β, α)`, and `p_k` is the beta-binomial mass function.

## References

* B. Charlesworth and K. Jain, *Purifying selection, drift, and reversible mutation with
  arbitrarily high mutation rates*, Genetics 198 (2014), 1587–1602, Eqs. (1)–(2), (16a)–(16d).
* A. Muyle, J. Ross-Ibarra and D. K. Seymour, *Gene body methylation is under selection in
  Arabidopsis thaliana*, Genetics 218 (2021), iyab061, Methods, Eqs. (2)–(3).
* S. Wright, *Evolution in Mendelian populations*, Genetics 16 (1931), 97–159.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open MathlibExt.Biology.PopulationGenetics.Diffusion
open MetaMathlibExt.GeneralizedHypergeometric
open Cslib.MachineLearning.Bayesian

namespace Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationSampling

/-- **Stationary law under selection–mutation balance.** For real $\sigma$, $\theta_1$ and
$\theta_2$, the measure on $\mathbb{R}$ obtained from Lebesgue measure on $(0, 1)$ with density
$m(x) / Z$, where $m(x) = 2 e^{2 \sigma x} x^{\theta_1 - 1} (1 - x)^{\theta_2 - 1}$ is
`selectionMutationSpeedDensity σ θ₁ θ₂` and $Z = \int_0^1 m(x)\,dx$ is
`selectionMutationPartition σ θ₁ θ₂`. Negative values of the density count as $0$, and
$x / 0 = 0$. -/
noncomputable def selectionMutationStationaryLaw (σ θ₁ θ₂ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity fun x =>
    ENNReal.ofReal (selectionMutationSpeedDensity σ θ₁ θ₂ x / selectionMutationPartition σ θ₁ θ₂)

-- Muyle, Ross-Ibarra and Seymour (2021), Eq. (2), print `₁F₁(β, α + β + n, γ)` in the
-- denominator; the normalization `∑ₖ p_k = 1` (checked in `DomainsTest`) needs
-- `₁F₁(β; α + β; γ)`, as in Charlesworth and Jain (2014), Eqs. (16b)–(16d).
/-- **Selection–mutation sample frequency spectrum, closed form.** For real $\alpha$, $\beta$ and
$\gamma$ and natural numbers $n$ and $k$,
$$p_k = \binom{n}{k} \frac{{}_1F_1(\beta + k; \alpha + \beta + n; \gamma)\,(\beta)_k\,
  (\alpha)_{n-k}}{{}_1F_1(\beta; \alpha + \beta; \gamma)\,(\alpha + \beta)_n},$$
where ${}_1F_1$ is `confluentHypergeometric`, $(x)_m = x (x + 1) \cdots (x + m - 1)$ is the
rising factorial, $n - k$ is truncated at $0$, and $x / 0 = 0$. -/
noncomputable def selectionMutationSpectrum (α β γ : ℝ) (n k : ℕ) : ℝ :=
  n.choose k * confluentHypergeometric (β + k) (α + β + n) γ * (ascPochhammer ℝ k).eval β *
      (ascPochhammer ℝ (n - k)).eval α /
    (confluentHypergeometric β (α + β) γ * (ascPochhammer ℝ n).eval (α + β))

/-! ### The stationary law -/

private theorem selectionMutationSpeedDensity_nonneg (σ θ₁ θ₂ : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ selectionMutationSpeedDensity σ θ₁ θ₂ x := by
  unfold selectionMutationSpeedDensity mutationSpeedDensity
  have h1 := Real.rpow_nonneg hx.1.le (θ₁ - 1)
  have h2 := Real.rpow_nonneg (sub_pos.2 hx.2).le (θ₂ - 1)
  positivity

private theorem measurable_selectionMutationSpeedDensity (σ θ₁ θ₂ : ℝ) :
    Measurable (selectionMutationSpeedDensity σ θ₁ θ₂) := by
  unfold selectionMutationSpeedDensity mutationSpeedDensity
  fun_prop

-- The stationary law is a probability measure for positive mutation parameters.
theorem isProbabilityMeasure_selectionMutationStationaryLaw (σ : ℝ) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    IsProbabilityMeasure (selectionMutationStationaryLaw σ θ₁ θ₂) := by
  constructor
  have hZ := selectionMutationPartition_pos σ hθ₁ hθ₂
  have hint : IntegrableOn
      (fun x => selectionMutationSpeedDensity σ θ₁ θ₂ x / selectionMutationPartition σ θ₁ θ₂)
      (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegrable_selectionMutationSpeedDensity σ hθ₁ hθ₂).div_const _)
  rw [selectionMutationStationaryLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx =>
        div_nonneg (selectionMutationSpeedDensity_nonneg σ θ₁ θ₂ hx) hZ.le)),
    integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← selectionMutationPartition, div_self hZ.ne', ENNReal.ofReal_one]

/-! ### Binomial sampling from the stationary law -/

-- For positive mutation parameters, the probability that a binomial sample of `n` chromosomes
-- from the stationary law carries exactly `k` copies is
-- `∫₀¹ C(n, k) x ^ k (1 - x) ^ (n - k) m(x) dx / Z`.
theorem binomialKernel_comp_selectionMutationStationaryLaw_real_singleton (σ : ℝ)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (n k : ℕ) :
    (binomialKernel n ∘ₘ selectionMutationStationaryLaw σ θ₁ θ₂).real {k} =
      (∫ x in (0 : ℝ)..1, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) *
        selectionMutationSpeedDensity σ θ₁ θ₂ x) / selectionMutationPartition σ θ₁ θ₂ := by
  set Z := selectionMutationPartition σ θ₁ θ₂ with hZdef
  set m := selectionMutationSpeedDensity σ θ₁ θ₂ with hmdef
  have hZ : 0 < Z := selectionMutationPartition_pos σ hθ₁ hθ₂
  set g : ℝ → ℝ := fun x => (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * m x / Z with hg
  have hgi : IntegrableOn g (Ioo 0 1) := by
    have h := ((intervalIntegrable_selectionMutationSpeedDensity σ hθ₁ hθ₂).continuousOn_mul
      (g := fun x : ℝ => (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
      (by fun_prop)).div_const Z
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h
  have hg0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x := fun x hx => by
    have := selectionMutationSpeedDensity_nonneg σ θ₁ θ₂ hx
    have h1 : 0 ≤ 1 - x := (sub_pos.2 hx.2).le
    simp only [hg]
    have := hx.1.le
    positivity
  have h1 : (binomialKernel n ∘ₘ selectionMutationStationaryLaw σ θ₁ θ₂) {k} =
      ∫⁻ x in Ioo 0 1, ENNReal.ofReal (g x) := by
    rw [Measure.bind_apply (measurableSet_singleton k) (Kernel.aemeasurable _),
      selectionMutationStationaryLaw, lintegral_withDensity_eq_lintegral_mul _
        ((measurable_selectionMutationSpeedDensity σ θ₁ θ₂).div_const Z).ennreal_ofReal
        ((binomialKernel n).measurable_coe (measurableSet_singleton k))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [Pi.mul_apply]
    rw [binomialKernel_apply_singleton n k hx.1.le hx.2.le,
      ← ENNReal.ofReal_mul (div_nonneg (selectionMutationSpeedDensity_nonneg σ θ₁ θ₂ hx) hZ.le)]
    congr 1
    simp only [hg]
    ring
  rw [Measure.real, h1, ← ofReal_integral_eq_lintegral_ofReal hgi
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg0)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hg0),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div]

-- The interval integral over `(0, 1)` as a set integral over the open interval.
private theorem intervalIntegral_eq_setIntegral_Ioo (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

-- The partition function in terms of Kummer's function, for `α, β > 0`.
private theorem selectionMutationPartition_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    selectionMutationPartition (γ / 2) β α =
      2 * (Real.Gamma β * Real.Gamma α / Real.Gamma (α + β) *
        confluentHypergeometric β (α + β) γ) := by
  rw [selectionMutationPartition, show α + β = β + α by ring,
    ← integral_exp_mul_rpow_mul_one_sub_rpow hβ hα γ, ← intervalIntegral.integral_const_mul,
    intervalIntegral_eq_setIntegral_Ioo, intervalIntegral_eq_setIntegral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only [selectionMutationSpeedDensity, mutationSpeedDensity]
  rw [show 2 * (γ / 2) * x = γ * x by ring]
  ring

-- The unnormalized sampling integral in terms of Kummer's function, for `α, β > 0` and `k ≤ n`.
private theorem integral_sample_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    ∫ x in (0 : ℝ)..1, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) *
        selectionMutationSpeedDensity (γ / 2) β α x =
      n.choose k * (2 * (Real.Gamma (β + k) * Real.Gamma (α + (n - k : ℕ)) /
        Real.Gamma (α + β + n) * confluentHypergeometric (β + k) (α + β + n) γ)) := by
  have hsum : β + k + (α + (n - k : ℕ)) = α + β + n := by
    rw [Nat.cast_sub hk]
    ring
  rw [← hsum, ← integral_exp_mul_rpow_mul_one_sub_rpow (by positivity) (by positivity) γ,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral_eq_setIntegral_Ioo, intervalIntegral_eq_setIntegral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [selectionMutationSpeedDensity, mutationSpeedDensity]
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  rw [show 2 * (γ / 2) * x = γ * x by ring, show β + k - 1 = (β - 1) + k by ring,
    show α + ((n - k : ℕ) : ℝ) - 1 = (α - 1) + (n - k : ℕ) by ring,
    Real.rpow_add_natCast hx0, Real.rpow_add_natCast hx1]
  ring

-- The closed form, for `α, β > 0`, every real `γ` and every `k`: the main computation.
theorem binomialKernel_comp_selectionMutationStationaryLaw_real_singleton_eq {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) (n k : ℕ) :
    (binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α).real {k} =
      selectionMutationSpectrum α β γ n k := by
  rw [binomialKernel_comp_selectionMutationStationaryLaw_real_singleton (γ / 2) hβ hα]
  rcases le_or_gt k n with hk | hk
  · rw [integral_sample_eq hα hβ γ hk, selectionMutationPartition_eq hα hβ γ,
      selectionMutationSpectrum]
    have hab : 0 < α + β := add_pos hα hβ
    have hG1 := Real.Gamma_add_nat_eq (a := β) k fun j _ => by positivity
    have hG2 := Real.Gamma_add_nat_eq (a := α) (n - k) fun j _ => by positivity
    have hG3 := Real.Gamma_add_nat_eq (a := α + β) n fun j _ => by positivity
    rw [hG1, hG2, hG3]
    have hM := (confluentHypergeometric_pos hβ hα γ).ne'
    rw [show β + α = α + β by ring] at hM
    have := (Real.Gamma_pos_of_pos hα).ne'
    have := (Real.Gamma_pos_of_pos hβ).ne'
    have := (Real.Gamma_pos_of_pos hab).ne'
    have := (ascPochhammer_pos n (α + β) hab).ne'
    field_simp
  · rw [Nat.choose_eq_zero_of_lt hk, selectionMutationSpectrum, Nat.choose_eq_zero_of_lt hk]
    simp

/-! ### Relabeling the states -/

-- `p_k = q_{n-k}` for `α, β > 0` and `k ≤ n`: relabeling `U ↔ M` replaces `(α, β, γ)` by
-- `(β, α, -γ)`.
theorem selectionMutationSpectrum_eq_swap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ)
    {n k : ℕ} (hk : k ≤ n) :
    selectionMutationSpectrum α β γ n k = selectionMutationSpectrum β α (-γ) n (n - k) := by
  have hsum : β + k + (α + (n - k : ℕ)) = α + β + n := by
    rw [Nat.cast_sub hk]
    ring
  have hK1 := confluentHypergeometric_eq_exp_mul_neg (a := β + k) (c := α + (n - k : ℕ))
    (by positivity) (by positivity) γ
  have hK2 := confluentHypergeometric_eq_exp_mul_neg hβ hα γ
  rw [hsum] at hK1
  rw [show β + α = α + β by ring] at hK2
  have hM := (confluentHypergeometric_pos hα hβ (-γ)).ne'
  unfold selectionMutationSpectrum
  rw [Nat.sub_sub_self hk, Nat.choose_symm hk, hK1, hK2, show β + α + (n : ℝ) = α + β + n by ring,
    show β + α = α + β by ring]
  have := (Real.exp_pos γ).ne'
  field_simp

private theorem binomialKernel_apply_Ioi (n : ℕ) (x : ℝ) : binomialKernel n x (Ioi n) = 0 := by
  change binomial n _ (Ioi n) = 0
  rw [← Set.biUnion_of_singleton (Ioi n), measure_biUnion_null_iff (Set.to_countable _)]
  intro k hk
  rw [binomial_singleton, Nat.choose_eq_zero_of_lt hk]
  simp

-- For `α, β > 0`, the count of `M` in the sample has the relabeled spectrum.
theorem map_binomialKernel_comp_selectionMutationStationaryLaw_real_singleton {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) (n j : ℕ) :
    ((binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α).map
        (fun k => n - k)).real {j} = selectionMutationSpectrum β α (-γ) n j := by
  set P := binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α with hP
  have := isProbabilityMeasure_selectionMutationStationaryLaw (γ / 2) hβ hα
  have hnull : P (Ioi n) = 0 := by
    rw [hP, Measure.bind_apply measurableSet_Ioi (Kernel.aemeasurable _)]
    simp [binomialKernel_apply_Ioi]
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton j)]
  rcases le_or_gt j n with hj | hj
  · have hpre : (fun k : ℕ => n - k) ⁻¹' {j} ⊆ {n - j} ∪ Ioi n := by
      intro k hk
      simp only [mem_preimage, mem_singleton_iff] at hk
      by_cases hkn : n < k
      · exact Or.inr hkn
      · left
        simp only [mem_singleton_iff]
        omega
    have hsub : ({n - j} : Set ℕ) ⊆ (fun k : ℕ => n - k) ⁻¹' {j} := by
      intro k hk
      simp only [mem_singleton_iff] at hk
      simp only [mem_preimage, mem_singleton_iff, hk]
      omega
    have heq : P ((fun k : ℕ => n - k) ⁻¹' {j}) = P {n - j} := by
      refine le_antisymm ?_ (measure_mono hsub)
      calc P ((fun k : ℕ => n - k) ⁻¹' {j}) ≤ P ({n - j} ∪ Ioi n) := measure_mono hpre
        _ ≤ P {n - j} + P (Ioi n) := measure_union_le _ _
        _ = P {n - j} := by rw [hnull, add_zero]
    rw [measureReal_def, heq, ← measureReal_def, hP,
      binomialKernel_comp_selectionMutationStationaryLaw_real_singleton_eq hα hβ γ n (n - j),
      selectionMutationSpectrum_eq_swap hα hβ γ (Nat.sub_le n j), Nat.sub_sub_self hj]
  · have hempty : (fun k : ℕ => n - k) ⁻¹' {j} = ∅ := by
      ext k
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      omega
    rw [hempty, measureReal_empty, selectionMutationSpectrum, Nat.choose_eq_zero_of_lt hj]
    simp

/-! ### Independent loci -/

-- For `α, β > 0`, the probability of the counts `obs i ≤ n` at `L` independent loci is
-- `∏ₖ p_k ^ d_k`, with `d_k` the number of loci with `k` copies.
theorem pi_binomialKernel_comp_selectionMutationStationaryLaw_real_singleton {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) (n L : ℕ) (obs : Fin L → ℕ) (hobs : ∀ i, obs i ≤ n) :
    (Measure.pi fun _ : Fin L =>
        binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α).real {obs} =
      ∏ k ∈ Finset.range (n + 1),
        selectionMutationSpectrum α β γ n k ^ (Finset.univ.filter fun i => obs i = k).card := by
  have := isProbabilityMeasure_selectionMutationStationaryLaw (γ / 2) hβ hα
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [← measureReal_def,
    binomialKernel_comp_selectionMutationStationaryLaw_real_singleton_eq hα hβ γ n]
  rw [Finset.prod_comp]
  refine Finset.prod_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hobs i))
  · have h0 : (Finset.univ.filter fun i => obs i = k) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hi
      exact hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [h0, Finset.card_empty, pow_zero]

/-! ### Exchanging the mutation parameters alone -/

-- For positive mutation parameters and `n = 1`, the probability of one copy is the stationary
-- mean.
private theorem binomialKernel_one_comp_real_singleton_one (σ : ℝ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) :
    (binomialKernel 1 ∘ₘ selectionMutationStationaryLaw σ θ₁ θ₂).real {1} =
      selectionMutationMean σ θ₁ θ₂ := by
  rw [binomialKernel_comp_selectionMutationStationaryLaw_real_singleton σ hθ₁ hθ₂,
    selectionMutationMean]
  simp

-- Exchanging `α` and `β` alone, keeping `γ` and the counted state, is not the law under the
-- opposite selection `-γ`.
theorem not_forall_selectionMutationSpectrum_swap_eq :
    ¬ ∀ α β γ : ℝ, 0 < α → 0 < β → ∀ n k : ℕ,
      selectionMutationSpectrum β α γ n k = selectionMutationSpectrum α β (-γ) n k := by
  intro h
  have h1 := h 1 1 2 one_pos one_pos 1 1
  rw [← binomialKernel_comp_selectionMutationStationaryLaw_real_singleton_eq one_pos one_pos,
    ← binomialKernel_comp_selectionMutationStationaryLaw_real_singleton_eq one_pos one_pos,
    binomialKernel_one_comp_real_singleton_one _ one_pos one_pos,
    binomialKernel_one_comp_real_singleton_one _ one_pos one_pos] at h1
  have hlt := strictMono_selectionMutationMean (θ₁ := 1) (θ₂ := 1) one_pos one_pos
    (show -2 / 2 < (2 : ℝ) / 2 by norm_num)
  exact hlt.ne h1.symm

/-! ### The sample frequency spectrum -/

/-- **Sample frequency spectrum under selection–mutation balance** (Charlesworth and Jain 2014,
Eqs. (16a)–(16d); Muyle, Ross-Ibarra and Seymour 2021, Eq. (3)). Let $\alpha > 0$ and
$\beta > 0$ (in the model, $\alpha = 4N_e\mu$ and $\beta = 4N_e\nu$, with $\mu$ the mutation rate
$U \to M$ and $\nu$ the rate $M \to U$), let $\gamma$ be real ($\gamma = 4N_e s$, with $s$ the
signed semidominant selection coefficient of $U$ relative to $M$, the per-allele advantage), and
let $n$ be a natural number. Let the frequency $x$ of $U$ have the law on $(0, 1)$ with density
proportional to $e^{\gamma x} x^{\beta - 1} (1 - x)^{\alpha - 1}$ (Wright's stationary density,
written as `selectionMutationStationaryLaw (γ / 2) β α`), and given $x$ let the number of copies
of $U$ in a sample of $n$ chromosomes be binomial $\mathrm{Bin}(n, x)$; the sample count then has
law `binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α`. Write
$$p_k(\alpha, \beta, \gamma) = \binom{n}{k}
  \frac{{}_1F_1(\beta + k; \alpha + \beta + n; \gamma)\,(\beta)_k\,(\alpha)_{n-k}}
    {{}_1F_1(\beta; \alpha + \beta; \gamma)\,(\alpha + \beta)_n}$$
(`selectionMutationSpectrum`), with ${}_1F_1$ Kummer's confluent hypergeometric function and
$(x)_m$ the rising factorial. Then:

1. for every natural $k$, the probability that the sample carries exactly $k$ copies of $U$ is
   $p_k(\alpha, \beta, \gamma)$ (for $k > n$ both are $0$);
2. for every natural $j$, the probability that the sample carries exactly $j$ copies of $M$
   (law of $n$ minus the count of $U$) is $q_j = p_j(\beta, \alpha, -\gamma)$;
3. $p_k(\alpha, \beta, \gamma) = q_{n-k}$ for $k \le n$;
4. for $L$ loci with independent histories, each with these parameters, and observed counts
   $c_1, \dots, c_L \le n$ of $U$, the probability of the observation (the likelihood of the
   parameters) is $\prod_{k=0}^{n} p_k(\alpha, \beta, \gamma)^{d_k}$, where $d_k$ is the number
   of loci with $c_i = k$, both segregating ($0 < k < n$) and fixed ($k = 0, n$) classes
   included;
5. exchanging $\alpha$ and $\beta$ alone does not give the probabilities of the opposite
   selection: it is not true that $p_k(\beta, \alpha, \gamma) = p_k(\alpha, \beta, -\gamma)$ for
   all $\alpha, \beta > 0$, real $\gamma$ and natural $n$, $k$. -/
theorem sampleSpectrum_selectionMutationStationaryLaw {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ : ℝ) (n : ℕ) :
    (∀ k : ℕ, (binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α).real {k} =
        selectionMutationSpectrum α β γ n k) ∧
      (∀ j : ℕ, ((binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α).map
          (fun k => n - k)).real {j} = selectionMutationSpectrum β α (-γ) n j) ∧
      (∀ k ≤ n, selectionMutationSpectrum α β γ n k =
        selectionMutationSpectrum β α (-γ) n (n - k)) ∧
      (∀ (L : ℕ) (c : Fin L → ℕ), (∀ i, c i ≤ n) →
        (Measure.pi fun _ : Fin L =>
            binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α).real {c} =
          ∏ k ∈ Finset.range (n + 1),
            selectionMutationSpectrum α β γ n k ^ (Finset.univ.filter fun i => c i = k).card) ∧
      ¬ ∀ α' β' γ' : ℝ, 0 < α' → 0 < β' → ∀ n' k' : ℕ,
        selectionMutationSpectrum β' α' γ' n' k' = selectionMutationSpectrum α' β' (-γ') n' k' :=
  ⟨binomialKernel_comp_selectionMutationStationaryLaw_real_singleton_eq hα hβ γ n,
    map_binomialKernel_comp_selectionMutationStationaryLaw_real_singleton hα hβ γ n,
    fun _ hk => selectionMutationSpectrum_eq_swap hα hβ γ hk,
    pi_binomialKernel_comp_selectionMutationStationaryLaw_real_singleton hα hβ γ n,
    not_forall_selectionMutationSpectrum_swap_eq⟩

/-! ### The neutral case -/

-- Without selection and for positive mutation parameters, the stationary law is the beta law
-- `Beta(θ₁, θ₂)`.
theorem selectionMutationStationaryLaw_zero {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    selectionMutationStationaryLaw 0 θ₁ θ₂ = betaMeasure θ₁ θ₂ := by
  have hZ : selectionMutationPartition 0 θ₁ θ₂ = 2 * beta θ₁ θ₂ := by
    rw [selectionMutationPartition, ← integral_mutationSpeedDensity hθ₁ hθ₂]
    congr 1
    funext x
    simp [selectionMutationSpeedDensity]
  rw [selectionMutationStationaryLaw, betaMeasure, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, betaPDF, betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩, hZ]
    congr 1
    simp only [selectionMutationSpeedDensity, mutationSpeedDensity, mul_zero, zero_mul,
      Real.exp_zero, one_mul]
    have := (beta_pos hθ₁ hθ₂).ne'
    field_simp
  · rw [indicator_of_notMem hx, betaPDF, betaPDFReal, ite_eq_right (fun h => hx ⟨h.1, h.2⟩),
      ENNReal.ofReal_zero]

-- With `γ = 0` the spectrum is the beta-binomial law (`Beta(β, α)`-mixed binomial).
theorem selectionMutationSpectrum_zero (α β : ℝ) (n k : ℕ) :
    selectionMutationSpectrum α β 0 n k = betaBinomialPMF n β α k := by
  rw [selectionMutationSpectrum, betaBinomialPMF, confluentHypergeometric_zero,
    confluentHypergeometric_zero, show β + α = α + β by ring]
  ring

end Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationSampling
