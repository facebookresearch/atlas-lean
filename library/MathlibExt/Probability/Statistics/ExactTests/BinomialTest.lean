/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import MathlibExt.Probability.Statistics.ExactTests.TailPValue
public import Mathlib.Probability.Distributions.Binomial

/-!
# The exact binomial test of a composite one-sided null

For `X ~ Bin(n, p)` and the one-sided null `p ≤ p₀`, the exact upper-tail p-value computed
under the boundary null `Bin(n, p₀)` is valid at every `p` in the null. The point-null case
`p = p₀` is `isValidPValue_upperTailPValue`; the composite case follows because the binomial
upper tail is nondecreasing in `p` (`monotoneOn_binomTail`).

Symmetrically, for the one-sided null `p ≥ p₀`, the exact lower-tail p-value computed under
the boundary null `Bin(n, p₀)` is valid at every `p` in the null. The point-null case is
`isValidPValue_lowerTailPValue`; the composite case follows because the binomial lower tail
is nonincreasing in `p` (again `monotoneOn_binomTail`, via `binomial_real_Iic`).

The formal proof uses exactly two ingredients: the p-value is computed at the boundary `p₀`, and
the binomial tail is monotone in the success probability. For a level `s`, the upper-tail
rejection event `{π(X) ≤ s}` is `{X ≥ k₀}` for the least cutoff `k₀` whose tail under
`Bin(n, p₀)` is at most `s`, and for `p ≤ p₀`, `P_p(X ≥ k₀) ≤ P_{p₀}(X ≥ k₀) ≤ s`. The
monotonicity ingredient is `monotoneOn_binomTail`.

## Main results

* `upperTail_binomial`: the upper tail of Mathlib's `binomial` measure is `binomTail`.
* `binomial_real_Iic`: the lower tail of Mathlib's `binomial` measure is `1 - binomTail`.
* `isValidPValue_upperTailPValue_binomial_of_le`
* `isValidPValue_lowerTailPValue_binomial_of_ge`

## References

* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer (2005),
  Lemma 3.3.1.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed.,
  Wiley, 1968 (binomial tails).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExt.Probability.Statistics.ExactTests

/-- The upper tail `P(X ≥ x)` of Mathlib's `Bin(n, p)` is `binomTail n x p`. -/
theorem upperTail_binomial (n x : ℕ) (p : unitInterval) :
    upperTail (binomial n p) x = binomTail n x p := by
  have hae : ∀ᵐ j ∂(binomial n p), j ≤ n := ae_le_of_hasLaw_binomial HasLaw.id
  have hset : {j : ℕ | x ≤ j} =ᵐ[binomial n p] (↑(Finset.Icc x n) : Set ℕ) := by
    filter_upwards [hae] with j hj
    simp [hj]
  rw [upperTail, measureReal_congr hset, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun j _ => binomial_real_singleton n j p

/-- If `p ≤ p₀`, then `Bin(n, p) A ≤ Bin(n, p₀) A` for every upper set `A ⊆ ℕ`: an upper set is
empty or a tail `{j | k ≤ j}`, and the binomial upper tail is nondecreasing in the success
probability (`monotoneOn_binomTail`). -/
private theorem binomial_le_binomial_of_isUpperSet {n : ℕ} {p p₀ : unitInterval}
    (hp : (p : ℝ) ≤ p₀) {A : Set ℕ} (hA : IsUpperSet A) :
    binomial n p A ≤ binomial n p₀ A := by
  obtain rfl | ⟨k, rfl⟩ := hA.eq_empty_or_Ici
  · simp
  have hmono : upperTail (binomial n p) k ≤ upperTail (binomial n p₀) k := by
    rw [upperTail_binomial, upperTail_binomial]
    exact monotoneOn_binomTail n k p.2 p₀.2 hp
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hmono

/-- **Exact binomial test of the composite one-sided null `p ≤ p₀`.** If `X ~ Bin(n, p)` with
`p ≤ p₀`, the exact upper-tail p-value computed under the boundary null `Bin(n, p₀)` is valid:
`μ {upperTail Bin(n, p₀) X ≤ s} ≤ s` for every `s ∈ [0, 1]`.

The proof combines the boundary p-value with `monotoneOn_binomTail`, the monotonicity of the
binomial upper tail in the success probability.

Source: Lehmann–Romano (2005), Lemma 3.3.1; Feller (1968) (binomial tails). -/
theorem isValidPValue_upperTailPValue_binomial_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p p₀ : unitInterval} (hp : (p : ℝ) ≤ p₀) {X : Ω → ℕ}
    (hX : HasLaw X (binomial n p) μ) :
    IsValidPValue μ (upperTailPValue (binomial n p₀) X) := by
  intro s hs
  have hA : IsUpperSet {k | upperTail (binomial n p₀) k ≤ s} :=
    fun _ _ hab h => (upperTail_antitone _ hab).trans h
  unfold upperTailPValue
  rw [hX.measure_eq (p := (upperTail (binomial n p₀) · ≤ s)) MeasurableSet.of_discrete]
  exact (binomial_le_binomial_of_isUpperSet hp hA).trans
    (isValidPValue_upperTailPValue HasLaw.id s hs)

/-- The lower tail `P(X ≤ x)` of Mathlib's `Bin(n, p)` is `1 - binomTail n (x + 1) p`. -/
theorem binomial_real_Iic (n x : ℕ) (p : unitInterval) :
    (binomial n p).real (Iic x) = 1 - binomTail n (x + 1) p := by
  have hc : Iic x = {j : ℕ | x + 1 ≤ j}ᶜ := by
    ext j
    simp only [mem_Iic, mem_compl_iff, mem_ofPred_eq, not_le]
    omega
  rw [hc, probReal_compl_eq_one_sub (MeasurableSet.of_discrete), ← upperTail,
    upperTail_binomial]

/-- **Exact binomial test of the composite one-sided null `p ≥ p₀`.** If `X ~ Bin(n, p)`
with `p₀ ≤ p`, the exact lower-tail p-value computed under the boundary null `Bin(n, p₀)`
is valid. -/
theorem isValidPValue_lowerTailPValue_binomial_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p p₀ : unitInterval} (hp : (p₀ : ℝ) ≤ (p : ℝ)) {X : Ω → ℕ}
    (hX : HasLaw X (binomial n p) μ) :
    IsValidPValue μ (lowerTailPValue (binomial n p₀) X) := by
  intro s hs
  have hA : IsLowerSet {k | lowerTail (binomial n p₀) k ≤ s} :=
    fun _ _ hab h => (lowerTail_mono _ hab).trans h
  have hle : binomial n p {k | lowerTail (binomial n p₀) k ≤ s} ≤
      binomial n p₀ {k | lowerTail (binomial n p₀) k ≤ s} := by
    rw [← compl_compl {k | lowerTail (binomial n p₀) k ≤ s},
      prob_compl_eq_one_sub (μ := binomial n p) MeasurableSet.of_discrete,
      prob_compl_eq_one_sub (μ := binomial n p₀) MeasurableSet.of_discrete]
    exact tsub_le_tsub_left (binomial_le_binomial_of_isUpperSet hp hA.compl) 1
  unfold lowerTailPValue
  rw [hX.measure_eq (p := (lowerTail (binomial n p₀) · ≤ s)) MeasurableSet.of_discrete]
  exact hle.trans (isValidPValue_lowerTailPValue HasLaw.id s hs)

end MathlibExt.Probability.Statistics.ExactTests
