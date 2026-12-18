/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.DiscreteBernoulliPrior
public import MathlibExt.GameTheory.MechanismDesign.GeometricPricing
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
import MathlibExt.Combinatorics.AP.VanDerWaerdenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A discrete boundary for comparing anonymous and sequential posted prices

Bidder `i` independently has value `2^(i+2)` with probability `2^(-(i+2))`, and zero
otherwise. Every anonymous price earns at most two, by the union bound and the geometric tail
(`geometricBernoulli_anonymousBenchmark_le`). Offering each bidder its high value earns at
least `n/2` in every fixed order (`geometricBernoulli_sequentialRevenue_ge`). Concavity of
each polygonal revenue curve is therefore not sufficient for a bounded ratio of the
sequential posted-pricing benchmark to the anonymous-pricing benchmark. This does not
contradict the approximation results for regular distributions: these laws are atomic, and
their raw quantile revenue curves are not concave.

The example is adapted from the irregular lower-bound instance of Alaei et al. (values `h^i`
with probability `h^(-i)` for `i = 1, …, n`, posted in decreasing order, with `h → ∞`): here
`h = 2` is fixed, the exponents run over `2, …, n + 1`, and the bounds hold for every `n` and
every order. The
observation that each marginal has a concave interpolated revenue polygon is this
development's own (`DiscreteBernoulliPrior`).

## References

* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games and Economic Behavior* 118 (2019), 494–510,
  doi:10.1016/j.geb.2018.08.003; arXiv:1507.02615v1, §5, Proposition 5.1: the irregular
  instance; §§3–4: the worst-case ratio `e` of the ex ante relaxation to anonymous pricing for
  regular distributions.
* S. Chawla, J. Hartline, D. Malec and B. Sivan, "Multi-parameter mechanism design and
  sequential posted pricing", *Proceedings of the 42nd ACM Symposium on Theory of Computing*
  (2010), 311–320; arXiv:0907.2435: sequential posted pricing.
* Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
  pricing", *Proceedings of the 51st ACM Symposium on Theory of Computing* (2019), 674–685;
  arXiv:1811.00763: the tight ratio for regular distributions.
-/

@[expose] public section

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The probability `geometricMass i` as a point of the unit interval. -/
noncomputable def geometricWeight (i : ℕ) : unitInterval :=
  ⟨geometricMass i, (geometricMass_pos i).le,
    (inv_lt_one_of_one_lt₀ (one_lt_geometricHigh i)).le⟩

/-- Marginal laws for `n` independent two-point buyers: bidder `i` has value
`geometricHigh i` with probability `geometricMass i`, and `0` otherwise. -/
noncomputable def geometricBernoulli (n : ℕ) (i : Fin n) : Measure ℝ :=
  bernoulliMeasure (geometricHigh i) 0 (geometricWeight i)

instance geometricBernoulli_isProbabilityMeasure (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (geometricBernoulli n i) := by
  unfold geometricBernoulli; infer_instance

/-- A measurable event has probability `geometricMass i` if it contains the high value, plus
`1 - geometricMass i` if it contains `0`. -/
theorem geometricBernoulli_real_apply {n : ℕ} (i : Fin n) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    (geometricBernoulli n i).real s =
      (if geometricHigh i ∈ s then geometricMass i else 0) +
        (if (0 : ℝ) ∈ s then 1 - geometricMass i else 0) := by
  rw [geometricBernoulli, bernoulliMeasure_real_apply _ hs]
  split_ifs <;> simp [geometricWeight]

/-- Each marginal agrees on both values with a finite prior whose interpolated revenue curve is
concave, while the marginal is not absolutely continuous with respect to Lebesgue measure and
its raw quantile revenue is not concave. -/
theorem geometricBernoulli_polygonal_boundary {n : ℕ} (i : Fin n) :
    let h := geometricHigh i
    let P := reciprocalBernoulliPrior h (one_lt_geometricHigh i)
    (∀ j, (geometricBernoulli n i).real {P.value j} = P.mass j) ∧
      P.IsRevenueCurve (reciprocalBernoulliPolygon h) ∧
      ConcaveOn ℝ (Set.Icc 0 1) (reciprocalBernoulliPolygon h) ∧
      ¬ (geometricBernoulli n i).AbsolutelyContinuous volume ∧
      ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun q => q * reciprocalBernoulliUpperQuantile h q) :=
  ⟨reciprocalBernoulliPrior_mass_eq (one_lt_geometricHigh i) rfl,
    reciprocalBernoulliPrior_isRevenueCurve (one_lt_geometricHigh i),
    reciprocalBernoulliPolygon_concave _,
    bernoulliMeasure_not_absolutelyContinuous (geometricMass_pos i),
    reciprocalBernoulli_rawRevenue_not_concave (one_lt_geometricHigh i)⟩

private theorem geometricBernoulli_real_Iio {n : ℕ} (i : Fin n) {p : ℝ} (hp : 0 < p) :
    (geometricBernoulli n i).real (Iio p) =
      1 - if p ≤ geometricHigh i then geometricMass i else 0 := by
  classical
  rw [geometricBernoulli_real_apply i measurableSet_Iio]
  by_cases h : p ≤ geometricHigh i
  · simp [h, hp, not_lt.mpr h]
  · simp [h, hp, lt_of_not_ge h]

private theorem geometricBernoulli_real_Ici_high {n : ℕ} (i : Fin n) :
    (geometricBernoulli n i).real (Ici (geometricHigh i)) = geometricMass i := by
  classical
  have hp := zero_lt_one.trans (one_lt_geometricHigh i)
  rw [geometricBernoulli_real_apply i measurableSet_Ici]
  simp [not_le.mpr hp]

/-- Every anonymous price `p ≥ 0` earns expected revenue at most two under the product law. -/
theorem geometricBernoulli_anonymousRevenue_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (∫ b, anonymousReceipt p b ∂Measure.pi (geometricBernoulli n)) ≤ 2 := by
  rw [expectedAnonymousRevenue_eq]
  rcases hp.eq_or_lt with hzero | hpos
  · simp [← hzero]
  let a : Fin n → ℝ := fun i => if p ≤ geometricHigh i then geometricMass i else 0
  have ht : ∀ i, (geometricBernoulli n i).real (Iio p) = 1 - a i :=
    fun i => geometricBernoulli_real_Iio i hpos
  simp only [ht]
  have ha : ∀ i, a i ∈ Icc (0 : ℝ) 1 := by
    intro i
    dsimp [a]
    split_ifs
    · exact ⟨(geometricMass_pos i).le, (inv_lt_one_of_one_lt₀ (one_lt_geometricHigh i)).le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hu := Erdos138.one_sub_sum_le_prod_one_sub univ a (fun i _ => (ha i).1)
    (fun i _ => (ha i).2)
  have hle : 1 - (∏ i, (1 - a i)) ≤ ∑ i, a i := by linarith
  exact (mul_le_mul_of_nonneg_left hle hp).trans (mul_sum_geometricMass_le_two n hp)

/-- Offering each bidder its high value, in any fixed order `σ`, earns expected revenue at least
`n/2`. -/
theorem geometricBernoulli_sequentialRevenue_ge (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (n : ℝ) / 2 ≤ sequentialPostedPriceRevenue (geometricBernoulli n) σ
      (fun i => geometricHigh i) := by
  rw [sequentialPostedPriceRevenue_eq]
  have ht (i : Fin n) : (geometricBernoulli n i).real (Iio (geometricHigh i)) =
      1 - geometricMass i := by
    rw [geometricBernoulli_real_Iio i (zero_lt_one.trans (one_lt_geometricHigh i))]
    simp
  simp only [ht, geometricBernoulli_real_Ici_high, ← mul_assoc,
    geometricHigh_mul_geometricMass, one_mul]
  calc
    (n : ℝ) / 2 = ∑ _ : Fin n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      let s := univ.filter (fun j => σ.symm j < σ.symm i)
      have hu := Erdos138.one_sub_sum_le_prod_one_sub s (fun j => geometricMass j.val)
        (fun j _ => (geometricMass_pos j).le)
        (fun j _ => (inv_lt_one_of_one_lt₀ (one_lt_geometricHigh j)).le)
      have hs : ∑ j ∈ s, geometricMass j.val ≤ ∑ j : Fin n, geometricMass j.val :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ _ => (geometricMass_pos j).le)
      exact (show (1 / 2 : ℝ) ≤ 1 - ∑ j ∈ s, geometricMass j.val by
        linarith [sum_geometricMass_le n]).trans hu

/-- The anonymous-pricing benchmark is at most two for every number of buyers. -/
theorem geometricBernoulli_anonymousBenchmark_le (n : ℕ) :
    anonymousPricingBenchmark (geometricBernoulli n) ≤ 2 := by
  apply (anonymousPricingBenchmark_le_iff (geometricBernoulli n)).mpr
  intro p hp
  simpa using ENNReal.ofReal_le_ofReal (geometricBernoulli_anonymousRevenue_le n hp)

/-- For every order `σ`, the sequential posted-pricing benchmark with that order is at least
`n/2`. -/
theorem geometricBernoulli_sequentialBenchmarkAt_ge (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ENNReal.ofReal ((n : ℝ) / 2) ≤ sequentialPostedPriceBenchmarkAt (geometricBernoulli n) σ :=
  (ENNReal.ofReal_le_ofReal (geometricBernoulli_sequentialRevenue_ge n σ)).trans
    (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt _ σ
      (p := fun i => geometricHigh i) (fun i => (zero_lt_one.trans (one_lt_geometricHigh i)).le))

/-- For every `C ≥ 0` there is a number of buyers `n` for which offering each bidder its high
value, in the identity order, earns more than `C` times the anonymous-pricing benchmark. -/
theorem exists_geometricBernoulli_highOffer_gt_mul_anonymous (C : ℝ) (hC : 0 ≤ C) :
    ∃ n, ENNReal.ofReal C * anonymousPricingBenchmark (geometricBernoulli n) <
      ENNReal.ofReal (sequentialPostedPriceRevenue (geometricBernoulli n) 1
        (fun i => geometricHigh i)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * C)
  refine ⟨n, ?_⟩
  calc
    _ ≤ ENNReal.ofReal C * 2 :=
      mul_le_mul_of_nonneg_left (geometricBernoulli_anonymousBenchmark_le n) zero_le
    _ = ENNReal.ofReal (C * 2) := by simp [ENNReal.ofReal_mul hC]
    _ < ENNReal.ofReal ((n : ℝ) / 2) := by
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.2 (by linarith)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (geometricBernoulli_sequentialRevenue_ge n 1)

/-- For every `C ≥ 0` there is a number of buyers `n` for which the sequential posted-pricing
benchmark exceeds `C` times the anonymous-pricing benchmark. -/
theorem exists_geometricBernoulli_sequentialBenchmark_gt_mul_anonymous (C : ℝ) (hC : 0 ≤ C) :
    ∃ n, ENNReal.ofReal C * anonymousPricingBenchmark (geometricBernoulli n) <
      sequentialPostedPriceBenchmark (geometricBernoulli n) := by
  obtain ⟨n, hn⟩ := exists_geometricBernoulli_highOffer_gt_mul_anonymous C hC
  exact ⟨n, hn.trans_le ((ofReal_sequentialPostedPriceRevenue_le_benchmarkAt
    (geometricBernoulli n) 1
    (fun i => (zero_lt_one.trans (one_lt_geometricHigh i)).le)).trans
      (sequentialPostedPriceBenchmarkAt_le _ 1))⟩

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
