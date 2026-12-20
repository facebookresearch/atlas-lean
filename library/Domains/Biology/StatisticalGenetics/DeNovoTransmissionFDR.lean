/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import MathlibExt.Probability.Distributions.Multinomial

import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import MathlibExt.Probability.Statistics.BinomialSizeMLE

/-!
# Estimating a trio's false discovery fraction from offspring observations

Of `y` putative singlet de novo mutations called in a parent, exactly `w` are true. We work
at this fixed unknown size, without a prior on `w`. A true call is *observed* in the child
with probability `q`, accounting for both inheritance and detection. False calls are almost
surely not observed. Mutually independent observations across true calls give a binomial count
over all candidates. For `0 < q < 1`, `0 < y` and `z ≤ y` observed calls, the largest size fit
on `[z, y]` gives the least fitted false fraction. This is a per-trio point estimate, not a
multiple-testing error guarantee.

With two siblings the trial for one true call is a **pair** of Boolean observations. Its two
components need not be independent merely because their marginal observation probabilities
are known. Under within-call independence and independence across calls, we obtain the
four-cell multinomial law. Its neither-observed cell counts only *true* calls; counting all
candidates would add the `y - w` spurious calls to that cell.

## Source

F. L. Wu et al., *A comparison of humans and baboons suggests germline mutation rates do not
track cell divisions*, PLoS Biology 18 (2020), e3000838, Methods, “Estimating FDRs”,
<https://doi.org/10.1371/journal.pbio.3000838>. The paper calibrates marginal observation
probabilities, assumes independence for the sibling product model, and specifies constrained
likelihood maximization. The floor formula and its tie convention below are derived results.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR

/-- Fix an embedding of the `w` true calls among `y` candidates. If their observation events
are measurable, mutually independent and each of probability `q ∈ [0, 1]`, and every other
candidate is almost surely unobserved, the number observed among all `y` has law `Binomial(w, q)`.
Here `w` is a fixed count, not a random variable on which the measure is conditioned. -/
theorem hasLaw_observedCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w y : ℕ}
    (trueCalls : Fin w ↪ Fin y) (seen : Fin y → Set Ω)
    {q : unitInterval} (hm : ∀ i, MeasurableSet (seen (trueCalls i)))
    (hind : iIndepSet (seen ∘ trueCalls) μ) (hq : ∀ i, μ.real (seen (trueCalls i)) = q)
    (hfalse : ∀ i ∉ Set.range trueCalls, ∀ᵐ ω ∂μ, ω ∉ seen i) :
    HasLaw (fun ω => {i | ω ∈ seen i}.ncard) (binomial w q) μ := by
  apply (hind.hasLaw_ncard_binomial hm hq).congr
  have hall : ∀ᵐ ω ∂μ, ∀ i, i ∉ Set.range trueCalls → ω ∉ seen i := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ Set.range trueCalls
    · simp [hi]
    · simpa [hi] using hfalse i hi
  filter_upwards [hall] with ω hω
  exact (Set.ncard_preimage_of_injective_subset_range trueCalls.injective
    (show {i | ω ∈ seen i} ⊆ Set.range trueCalls from fun i hi => by
      by_contra h
      exact hω i h hi)).symm

/-- The fitted false fraction is `(y - fitted) / y`, with subtraction in the natural numbers
and division in the reals. For `0 < y` and `fitted ≤ y` it estimates the proportion of spurious
candidates; it returns zero if `y = 0` or `fitted > y`. -/
noncomputable def falseDiscoveryFraction (y fitted : ℕ) : ℝ := ((y - fitted : ℕ) : ℝ) / y

/-- For `0 < y` candidates and a feasible fitted true count `w ≤ y`, the fitted false fraction
is `1 - w/y`, with real division. -/
theorem falseDiscoveryFraction_eq {w y : ℕ} (hy : 0 < y) (hw : w ≤ y) :
    falseDiscoveryFraction y w = 1 - (w : ℝ) / y := by
  have hy' : (y : ℝ) ≠ 0 := by positivity
  rw [falseDiscoveryFraction, Nat.cast_sub hw, sub_div, div_self hy']

/-- For `0 < y` candidates, `z` observed calls and a fitted true count `z ≤ w ≤ y`, the fitted
false fraction lies in `[0, 1 - z/y]`. -/
theorem falseDiscoveryFraction_mem {w y z : ℕ} (hy : 0 < y) (hw : w ∈ Set.Icc z y) :
    falseDiscoveryFraction y w ∈ Set.Icc 0 (1 - (z : ℝ) / y) := by
  rw [falseDiscoveryFraction_eq hy hw.2]
  have hden : (0 : ℝ) < y := by exact_mod_cast hy
  exact ⟨sub_nonneg.mpr ((div_le_one hden).mpr (Nat.cast_le.mpr hw.2)),
    sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hw.1) hden.le) _⟩

/-- For `0 < y` and any natural `k`, the false fraction at `min y k` is `max 0 (1 - k/y)`.
This clipping identity does not assume that `k` was chosen by fitting a likelihood. -/
theorem falseDiscoveryFraction_min {y : ℕ} (hy : 0 < y) (k : ℕ) :
    falseDiscoveryFraction y (min y k) = max 0 (1 - (k : ℝ) / y) := by
  have hden : (0 : ℝ) < y := by exact_mod_cast hy
  rw [falseDiscoveryFraction_eq hy (min_le_left _ _)]
  rcases le_total y k with h | h
  · rw [min_eq_left h, div_self hden.ne', sub_self, max_eq_left]
    exact sub_nonpos.mpr ((one_le_div hden).mpr (Nat.cast_le.mpr h))
  · rw [min_eq_right h, max_eq_right]
    exact sub_nonneg.mpr ((div_le_one hden).mpr (Nat.cast_le.mpr h))

/-- For `0 < q < 1`, `0 < y` candidates and `z ≤ y` observed calls, consider all sizes in
`[z, y]` maximizing the binomial mass at `z`. The least of their fitted false fractions is
`max 0 (1 - ⌊z/q⌋₊ / y)`, attained at `min y ⌊z/q⌋₊`. The size fit need not be unique. -/
theorem isLeast_fitted_falseDiscoveryFraction {y z : ℕ} {q : unitInterval}
    (hq : 0 < (q : ℝ))
    (hq' : (q : ℝ) < 1) (hy : 0 < y) (hzy : z ≤ y) :
    IsLeast (falseDiscoveryFraction y '' {n ∈ Set.Icc z y |
      IsMaxOn (fun m => (binomial m q).real {z}) (Set.Icc z y) n})
      (max 0 (1 - (⌊z / (q : ℝ)⌋₊ : ℝ) / y)) := by
  set k := ⌊z / (q : ℝ)⌋₊
  have hden : (0 : ℝ) < y := by exact_mod_cast hy
  have hfit := binomial_size_mle hq hq' hzy
  have hformula := falseDiscoveryFraction_min hy k
  refine ⟨⟨min y k, hfit, hformula⟩, ?_⟩
  rintro _ ⟨w, ⟨hw, hmax⟩, rfl⟩
  have hstep := ((isMaxOn_binomial_size_iff hq hq' hw.1 hw.2).mp hmax).1
  have hle : w ≤ min y k := le_min hw.2 (Nat.le_floor hstep)
  rw [← hformula, falseDiscoveryFraction_eq hy (min_le_left _ _), falseDiscoveryFraction_eq hy hw.2]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hden.le) _

/-- Product-model probability of an ordered pair of sibling observations. For `q₁, q₂ ∈ [0, 1]`,
the factor for child `j` is `qⱼ` if observed and `1 - qⱼ` otherwise. The cell weight is the
product of the two factors; this defines the table rather than asserting independence. -/
noncomputable def siblingPatternProb (q₁ q₂ : unitInterval) (pattern : Bool × Bool) : ℝ :=
  (if pattern.1 then (q₁ : ℝ) else 1 - q₁) * (if pattern.2 then (q₂ : ℝ) else 1 - q₂)

/-- For observation probabilities `q₁, q₂ ∈ [0, 1]`, the product weight of each ordered pair
of observed or unobserved sibling statuses is nonnegative. -/
theorem siblingPatternProb_nonneg (q₁ q₂ : unitInterval) (b : Bool × Bool) :
    0 ≤ siblingPatternProb q₁ q₂ b := by
  exact mul_nonneg (ite_nonneg q₁.2.1 (sub_nonneg.mpr q₁.2.2))
    (ite_nonneg q₂.2.1 (sub_nonneg.mpr q₂.2.2))

/-- For any `q₁, q₂ ∈ [0, 1]`, the product weights of the four ordered sibling observation
patterns (neither, first only, second only, both) sum to one. -/
theorem sum_siblingPatternProb (q₁ q₂ : unitInterval) :
    ∑ b, siblingPatternProb q₁ q₂ b = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, siblingPatternProb, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- For `q₁, q₂ ∈ [0, 1]`, the product of the two Bernoulli laws with these true probabilities
assigns the singleton `{b}` mass `siblingPatternProb q₁ q₂ b` for each ordered Boolean pair `b`. -/
theorem siblingProduct_atom (q₁ q₂ : unitInterval) (b : Bool × Bool) :
    ((bernoulliMeasure true false q₁).prod (bernoulliMeasure true false q₂)).real {b} =
      siblingPatternProb q₁ q₂ b := by
  obtain ⟨b, c⟩ := b
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  cases b <;> cases c <;> simp [siblingPatternProb]

/-- A Boolean status is characterized by its positive-observation probability; the other
atom is its complement on the probability space. -/
private theorem hasLaw_status {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Bool} (hm : Measurable X)
    {q : unitInterval} (hq : μ.real (X ⁻¹' {true}) = q) :
    HasLaw X (bernoulliMeasure true false q) μ := by
  refine ⟨hm.aemeasurable, Measure.ext_of_measureReal_singleton fun b => ?_⟩
  rw [map_measureReal_apply hm (measurableSet_singleton b)]
  cases b with
  | true => simpa using hq
  | false =>
    have hc : X ⁻¹' {false} = (X ⁻¹' {true})ᶜ := by
      ext ω
      cases h : X ω <;> simp [h]
    rw [hc, measureReal_compl (hm (measurableSet_singleton true)), hq]
    simp

/-- On a probability space, let the two sibling statuses for one call be independent,
measurable Booleans with true probabilities `q₁` and `q₂`. The probability of observing
any ordered pattern `b` is its product weight `siblingPatternProb q₁ q₂ b`. -/
theorem measureReal_siblingPattern {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → Bool}
    (hmX : Measurable X) (hmY : Measurable Y) (hsib : IndepFun X Y μ) {q₁ q₂ : unitInterval}
    (h₁ : μ.real (X ⁻¹' {true}) = q₁) (h₂ : μ.real (Y ⁻¹' {true}) = q₂) (b : Bool × Bool) :
    μ.real {ω | (X ω, Y ω) = b} = siblingPatternProb q₁ q₂ b := by
  have h := hsib.hasLaw_prod (hasLaw_status hmX h₁) (hasLaw_status hmY h₂)
  rw [h.measureReal_eq (p := (· = b)) (measurableSet_singleton b), Set.ofPred_eq_eq_singleton]
  exact siblingProduct_atom q₁ q₂ b

/-- For `w` true calls, suppose the two measurable Boolean observations for each call are
independent with true probabilities `q₁` and `q₂` common across calls. Suppose also that the
ordered pairs are mutually independent across calls. Their four cell counts have the multinomial
law of size `w` with weights `siblingPatternProb q₁ q₂`, including when a marginal is 0 or 1. -/
theorem hasLaw_siblingCounts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : ℕ}
    {X Y : Fin w → Ω → Bool} (hmX : ∀ i, Measurable (X i))
    (hmY : ∀ i, Measurable (Y i)) (hsib : ∀ i, IndepFun (X i) (Y i) μ)
    (hcalls : iIndepFun (fun i ω => (X i ω, Y i ω)) μ) {q₁ q₂ : unitInterval}
    (h₁ : ∀ i, μ.real (X i ⁻¹' {true}) = q₁) (h₂ : ∀ i, μ.real (Y i ⁻¹' {true}) = q₂) :
    HasLaw (fun ω b => #{i | (X i ω, Y i ω) = b})
      (multinomial w (siblingPatternProb q₁ q₂)
        (siblingPatternProb_nonneg q₁ q₂) (sum_siblingPatternProb q₁ q₂)).toMeasure μ := by
  have := hcalls.isProbabilityMeasure
  convert hcalls.hasLaw_fin_histogram (fun i => (hsib i).hasLaw_prod
    (hasLaw_status (hmX i) (h₁ i)) (hasLaw_status (hmY i) (h₂ i))) using 1
  congr 2
  exact (funext (siblingProduct_atom q₁ q₂)).symm

end Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR
