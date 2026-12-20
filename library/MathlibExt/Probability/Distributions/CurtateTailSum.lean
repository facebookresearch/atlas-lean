/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Curtate lifetime as a tail sum

For a random variable `T` with values in `[0, ∞]` and its integer part `⌊T⌋`, with `⌊∞⌋ = ∞`,
the expectation of `⌊T⌋` is the tail sum `∑_{k ≥ 1} P(T ≥ k)` in `[0, ∞]`; when `T` has no atoms
at the integers, it is also `∑_{k ≥ 1} P(T > k)`. For the future lifetime of a life aged `x`, this
is the curtate expectation of life.

## Main results

* `lintegral_curtate_eq_tsum`: the pointwise identity `⌊T⌋ = ∑_{k ≥ 1} 1{T ≥ k}` and the two tail
  sums.

The other declaration is a private helper.

## Implementation notes

The theorem integrates with the lower Lebesgue integral `∫⁻` against any measure `μ`, so the
identities hold in `[0, ∞]` without any integrability assumption; for a probability measure the
integral is the expectation and the masses of the events are their probabilities. The
integer part of `t < ∞` is `⌊t.toNNReal⌋₊`. The truncated real version, for `min ⌊T⌋₊ n` and a
finite sum, is `integral_min_natFloor_eq_sum`. The tail-sum formula for a random time with values
in `ℕ ∪ {∞}` is `MeasureTheory.lintegral_enat_eq_tsum`; applying it to `⌊T⌋` would save no work
over the pointwise identity used here, and would import `WaldInequalities`.

## References

* D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life Contingent
  Risks*, Cambridge University Press (not read).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.Finance.CurtateTruncation

private theorem curtate_eq_tsum (t : ℝ≥0∞) :
    (if t = ∞ then ∞ else (⌊t.toNNReal⌋₊ : ℝ≥0∞)) =
      ∑' k : ℕ, (if (k : ℝ≥0∞) + 1 ≤ t then 1 else 0) := by
  rcases eq_or_ne t ∞ with rfl | ht
  · simp only [ite_true, le_top]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  · simp only [ht, ↓reduceIte]
    have key : ∀ k : ℕ, ((k : ℝ≥0∞) + 1 ≤ t ↔ k < ⌊t.toNNReal⌋₊) := by
      intro k
      rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity), ← ENNReal.coe_le_coe,
        ENNReal.coe_toNNReal ht]
      push_cast
      rfl
    rw [tsum_eq_sum (s := Finset.range ⌊t.toNNReal⌋₊) fun k hk => by
      simp only [Finset.mem_range] at hk
      simp only [key, hk, ↓reduceIte]]
    simp only [key, Finset.sum_boole]
    rw [Finset.filter_true_of_mem fun x hx => Finset.mem_range.mp hx, Finset.card_range]

/-- **Curtate lifetime as a tail sum, for any measure.** Let $T$ be a random variable with
values in $[0, \infty]$ and let $\lfloor T \rfloor$ be its integer part, with
$\lfloor \infty \rfloor = \infty$. Then $\lfloor T \rfloor = \sum_{k \ge 1} \mathbf 1\{T \ge k\}$
pointwise, and

$$\mathbb E\,\lfloor T \rfloor = \sum_{k=1}^\infty \mathbb P(T \ge k) \qquad
\text{in } [0, \infty].$$

If $T$ has no atoms at the integers, then
$\mathbb E\,\lfloor T \rfloor = \sum_{k \ge 1} \mathbb P(T > k)$. For the future lifetime $T_x$ of
a life aged $x$, $\mathbb E\,\lfloor T_x \rfloor$ is the curtate expectation of life $e_x$ and
$\mathbb P(T_x > k)$ is the survival probability ${}_k p_x$.

The probability and life-contingency formulas above use a probability measure. More generally,
for any measure $\mu$ on the sample space and measurable $T$, the same identities hold with
expectation replaced by the nonnegative integral against $\mu$ and each $\mathbb P(A)$ by the
mass $\mu(A)$.

Source: derived here. The page cites D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial
Mathematics for Life Contingent Risks*, Cambridge University Press (not read). -/
theorem lintegral_curtate_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Ω → ℝ≥0∞} (hT : Measurable T) :
    (∀ ω, (if T ω = ∞ then ∞ else (⌊(T ω).toNNReal⌋₊ : ℝ≥0∞)) =
      ∑' k : ℕ, (if (k : ℝ≥0∞) + 1 ≤ T ω then 1 else 0)) ∧
    ∫⁻ ω, (if T ω = ∞ then ∞ else (⌊(T ω).toNNReal⌋₊ : ℝ≥0∞)) ∂μ =
      ∑' k : ℕ, μ {ω | (k : ℝ≥0∞) + 1 ≤ T ω} ∧
    ((∀ k : ℕ, μ {ω | T ω = k} = 0) →
      ∫⁻ ω, (if T ω = ∞ then ∞ else (⌊(T ω).toNNReal⌋₊ : ℝ≥0∞)) ∂μ =
        ∑' k : ℕ, μ {ω | (k : ℝ≥0∞) + 1 < T ω}) := by
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | (k : ℝ≥0∞) + 1 ≤ T ω} :=
    fun k => hT measurableSet_Ici
  have hsum : ∫⁻ ω, (if T ω = ∞ then ∞ else (⌊(T ω).toNNReal⌋₊ : ℝ≥0∞)) ∂μ =
      ∑' k : ℕ, μ {ω | (k : ℝ≥0∞) + 1 ≤ T ω} := by
    simp_rw [curtate_eq_tsum]
    rw [lintegral_tsum fun k =>
      (Measurable.ite (hmeas k) measurable_const measurable_const).aemeasurable]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator_one (hmeas k)]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator_apply]
  refine ⟨fun ω => curtate_eq_tsum (T ω), hsum, fun hatom => ?_⟩
  rw [hsum]
  refine tsum_congr fun k => le_antisymm ?_ (measure_mono fun ω hω =>
    (le_of_lt (show (k : ℝ≥0∞) + 1 < T ω from hω) : (k : ℝ≥0∞) + 1 ≤ T ω))
  calc μ {ω | (k : ℝ≥0∞) + 1 ≤ T ω}
      ≤ μ ({ω | (k : ℝ≥0∞) + 1 < T ω} ∪ {ω | T ω = ((k + 1 : ℕ) : ℝ≥0∞)}) := by
        refine measure_mono fun ω hω => ?_
        rcases (show (k : ℝ≥0∞) + 1 ≤ T ω from hω).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr (by push_cast; exact h.symm)
    _ ≤ μ {ω | (k : ℝ≥0∞) + 1 < T ω} + μ {ω | T ω = ((k + 1 : ℕ) : ℝ≥0∞)} :=
        measure_union_le _ _
    _ = μ {ω | (k : ℝ≥0∞) + 1 < T ω} := by rw [hatom (k + 1), add_zero]

end MathlibExt.Probability.Finance.CurtateTruncation
