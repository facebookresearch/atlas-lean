/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's inequality from a product bound on the moment-generating function

Hoeffding's inequality for a sum of bounded centred random variables uses independence only
through one fact: the moment-generating function of the sum is the product of those of the
summands. This file proves the same tail bound when, at every `λ ≥ 0`, the moment-generating
function of the sum is only at most that product, with no independence assumed.

## Implementation notes

Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) bounds
each factor by `exp (cᵢ λ ^ 2 / 2)` with `cᵢ = ((bᵢ - aᵢ) / 2) ^ 2`. Chernoff's bound
(`ProbabilityTheory.measure_ge_le_exp_mul_mgf`) at `λ = ε / C`, where `C = ∑ cᵢ`, then gives
`exp (-ε ^ 2 / (2 * C))`, as in the proof of `ProbabilityTheory.HasSubgaussianMGF.measure_ge_le`.
That theorem cannot be applied directly: the hypothesis bounds the moment-generating function of
the sum only at `λ ≥ 0`, so the sum need not be sub-Gaussian with parameter `C` in Mathlib's
two-sided sense.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Hoeffding's inequality from a product bound on the moment-generating function.** Let $P$
be a probability measure and $s$ a finite index set, and for each $i \in s$ let $X_i$ be a real
random variable with mean $0$ and $a_i \le X_i \le b_i$ almost surely. Let
$S = \sum_{i \in s} X_i$, and suppose that for every $\lambda \ge 0$ the moment-generating
function of $S$ is at most the product of those of the summands:
$$E\bigl[e^{\lambda S}\bigr] \le \prod_{i \in s} E\bigl[e^{\lambda X_i}\bigr].$$
No independence is assumed. Let $C = \sum_{i \in s} ((b_i - a_i)/2)^2$. Then for every
$\varepsilon \ge 0$,
$$P(S \ge \varepsilon) \le \exp\bigl(-\varepsilon^2/(2C)\bigr).$$
When $C = 0$ the exponent is read with the convention $x/0 = 0$, so the right side is $1$ and the
bound is trivial. For independent summands the moment-generating function of the sum equals the
product, and the bound is Hoeffding's inequality.

Source: derived here. Background: for independent summands this is Hoeffding's inequality,
W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
American Statistical Association 58 (1963), 13–30, Theorem 2 (not read; unverified); the bound on
each factor is Hoeffding's lemma, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine
Learning: From Theory to Algorithms*, Cambridge University Press (2014), Lemma B.7 (p. 426) (not
read; unverified). -/
theorem measure_sum_ge_le_of_mgf_sum_le_prod [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    {s : Finset ι} {a b : ι → ℝ} (hm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) (hc : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hdom : ∀ t, 0 ≤ t → mgf (∑ i ∈ s, X i) P t ≤ ∏ i ∈ s, mgf (X i) P t)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-ε ^ 2 / (2 * ∑ i ∈ s, ((b i - a i) / 2) ^ 2)) := by
  set C := ∑ i ∈ s, ((b i - a i) / 2) ^ 2 with hC
  -- Hoeffding's lemma bounds each factor of the product.
  have hmgf : ∀ t, 0 ≤ t → mgf (∑ i ∈ s, X i) P t ≤ exp (C * t ^ 2 / 2) := by
    intro t ht
    refine (hdom t ht).trans ?_
    calc ∏ i ∈ s, mgf (X i) P t ≤ ∏ i ∈ s, exp (((b i - a i) / 2) ^ 2 * t ^ 2 / 2) := by
          refine Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i hi => ?_
          have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm i hi) (hb i hi)
            (hc i hi)).mgf_le t
          have hcoe : (((‖b i - a i‖₊ / 2) ^ 2 : NNReal) : ℝ) = ((b i - a i) / 2) ^ 2 := by
            simp [div_pow, sq_abs]
          rwa [hcoe] at h
      _ = exp (C * t ^ 2 / 2) := by rw [← exp_sum, hC, sum_mul, sum_div]
  -- The sum is bounded, so its exponential moments are finite.
  have hint : ∀ t, Integrable (fun ω => exp (t * (∑ i ∈ s, X i) ω)) P := fun t =>
    integrable_exp_mul_of_mem_Icc (a := ∑ i ∈ s, a i) (b := ∑ i ∈ s, b i)
      (Finset.aemeasurable_sum s hm) (by
        filter_upwards [(Filter.eventually_all_finset s).2 hb] with ω hω
        simp only [Finset.sum_apply]
        exact ⟨sum_le_sum fun i hi => (hω i hi).1, sum_le_sum fun i hi => (hω i hi).2⟩)
  have hset : {ω | ε ≤ ∑ i ∈ s, X i ω} = {ω | ε ≤ (∑ i ∈ s, X i) ω} := by
    simp only [Finset.sum_apply]
  rw [hset]
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
  rcases hC0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, exp_zero]
    exact measureReal_le_one
  -- Chernoff's bound at `λ = ε / C`.
  have ht0 : 0 ≤ ε / C := div_nonneg hε hpos.le
  calc P.real {ω | ε ≤ (∑ i ∈ s, X i) ω}
      ≤ exp (-(ε / C) * ε) * mgf (∑ i ∈ s, X i) P (ε / C) :=
        measure_ge_le_exp_mul_mgf ε ht0 (hint _)
    _ ≤ exp (-(ε / C) * ε) * exp (C * (ε / C) ^ 2 / 2) := by
        gcongr
        exact hmgf _ ht0
    _ = exp (-ε ^ 2 / (2 * C)) := by
        rw [← exp_add]
        congr 1
        field_simp
        ring

end MathlibExt.Probability
