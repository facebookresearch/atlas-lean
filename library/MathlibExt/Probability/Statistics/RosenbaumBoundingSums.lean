/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LindebergFeller
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal limit for Rosenbaum's bounding sums

For each number of pairs, the scores are fixed and the success indicators are independent.
The largest squared score controls every centered summand after standardization. If its
share of the sum of squared scores vanishes, then eventually all the truncated moments
in the Lindeberg condition are zero.
-/

open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- Separate the Bernoulli calculation from the growth assumption on the scores.
private lemma rosenbaum_score_moments {p : Set.Icc (0 : ℝ) 1} {B : Ω → Bool}
    (hB : HasLaw B (bernoulliMeasure true false p) μ) (a : ℝ) :
    let X := fun ω => a * ((if B ω then 1 else 0 : ℝ) - p)
    (∫ ω, X ω ∂μ) = 0 ∧ Integrable (fun ω => X ω ^ 2) μ ∧
      (∫ ω, X ω ^ 2 ∂μ) = (p : ℝ) * (1 - p) * a ^ 2 := by
  let g : Bool → ℝ := fun b => a * ((if b then 1 else 0 : ℝ) - p)
  have hg := integrable_bernoulliMeasure true false p g
  have hg2 := integrable_bernoulliMeasure true false p (fun b => g b ^ 2)
  refine ⟨(hB.integral_comp hg.aestronglyMeasurable).trans ?_, hB.integrable_comp hg2,
    (hB.integral_comp hg2.aestronglyMeasurable).trans ?_⟩
  · rw [integral_bernoulliMeasure]
    simp [g, smul_eq_mul]
    ring
  · rw [integral_bernoulliMeasure]
    simp [g, smul_eq_mul]
    ring

-- A row can have arbitrarily small total variance. Only the relative size matters.
private lemma rosenbaum_lindeberg (μ : Measure Ω) (q : ℕ → ℕ → ℝ≥0)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < n → 0 < R n) {v : ℝ} (hv : 0 < v)
    (hmax : Tendsto (fun n => ((range n).sup fun i => q n i ^ 2).toReal / R n)
      atTop (𝓝 0))
    (X : ℕ → ℕ → Ω → ℝ) (hX : ∀ n i ω, |X n i ω| ≤ (q n i : ℝ)) :
    LindebergConditionTriangular (fun n i ω => X n i ω / Real.sqrt (v * R n)) μ := by
  intro ε hε
  have hεv : 0 < ε ^ 2 * v := mul_pos (pow_pos hε 2) hv
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmax.eventually (gt_mem_nhds hεv), eventually_gt_atTop 0] with n hn hn0
  symm
  refine sum_eq_zero fun i hi => ?_
  have hM : (q n i : ℝ) ^ 2 ≤ ((range n).sup fun j => q n j ^ 2).toReal := by
    rw [← NNReal.coe_pow]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => q n j ^ 2) hi)
  have hden : 0 < v * R n := mul_pos hv (hR n hn0)
  have hsmall (ω : Ω) : |X n i ω / Real.sqrt (v * R n)| < ε := by
    refine abs_lt_of_sq_lt_sq ?_ hε.le
    rw [div_pow, Real.sq_sqrt hden.le, div_lt_iff₀ hden, ← mul_assoc]
    have hsq : X n i ω ^ 2 ≤ (q n i : ℝ) ^ 2 :=
      sq_le_sq.mpr ((hX n i ω).trans (le_abs_self _))
    exact (hsq.trans hM).trans_lt ((div_lt_iff₀ (hR n hn0)).mp hn)
  have hzero (ω : Ω) :
      Set.indicator {ω' | ε < |X n i ω' / Real.sqrt (v * R n)|} (1 : Ω → ℝ) ω = 0 := by
    apply Set.indicator_of_notMem
    exact not_lt_of_ge (hsmall ω).le
  simp [hzero]

/-- **Normal limit for Rosenbaum's bounding sums.** Fix a success probability `0 < p < 1`.
In each row `n`, let the first `n` entries of `B n` be independent measurable Bernoulli
variables with probability `p` of `true`. Give the pairs fixed nonnegative real scores `q n i`,
with positive sum of squares in every nonempty row. Suppose the largest squared score
divided by that sum tends to zero. Then the raw sum of the scores of the successes,
centered by `p` times the sum of the scores and divided by its standard deviation
`√(p (1 - p) ∑ᵢ qᵢ²)`, converges in distribution to the standard normal, tested against
every bounded continuous real function. The rows need not be independent of one another.

For a fixed `Γ ≥ 1`, the upper and lower bounding sums use `p = Γ / (1 + Γ)` and
`p = 1 / (1 + Γ)` respectively. Row zero plays no role in the limit.

Source: [Q. Zhao, *On sensitivity value of pair-matched observational studies*
(arXiv:1702.03442v2, §2, pp. 3–4, (2.1), construction before (2.3), (2.4) and the
following score condition)][zhao2017sensitivity]. This is the raw-sum form of (2.4)
using the normalization of (2.1). -/
public theorem rosenbaum_bounding_sums_clt [IsProbabilityMeasure μ]
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (q : ℕ → ℕ → ℝ≥0) (B : ℕ → ℕ → Ω → Bool)
    (hind : ∀ n, iIndepFun ((range n).restrict (B n)) μ)
    (hmeas : ∀ n, ∀ i ∈ range n, Measurable (B n i))
    (hlaw : ∀ n, ∀ i ∈ range n,
      μ.map (B n i) = bernoulliMeasure true false ⟨p, hp.1.le, hp.2.le⟩)
    (hpos : ∀ n, 0 < n → 0 < ∑ i ∈ range n, (q n i : ℝ) ^ 2)
    (hmax : Tendsto (fun n => ((range n).sup fun i => q n i ^ 2).toReal /
      (∑ i ∈ range n, (q n i : ℝ) ^ 2)) atTop (𝓝 0)) :
    ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μ.map (fun ω =>
        ((∑ i ∈ range n, (q n i : ℝ) * (if B n i ω then 1 else 0)) -
          p * ∑ i ∈ range n, (q n i : ℝ)) /
        Real.sqrt (p * (1 - p) * ∑ i ∈ range n, (q n i : ℝ) ^ 2))))
        atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 1))) := by
  let v := p * (1 - p)
  have hv : 0 < v := mul_pos hp.1 (sub_pos.mpr hp.2)
  let R := fun n => ∑ i ∈ range n, (q n i : ℝ) ^ 2
  let g : ℕ → ℕ → Bool → ℝ := fun n i b => (q n i : ℝ) * ((if b then 1 else 0 : ℝ) - p)
  let X := fun n i ω => g n i (B n i ω)
  have hmom (n i : ℕ) (hi : i ∈ range n) :
      (∫ ω, X n i ω ∂μ) = 0 ∧ Integrable (fun ω => X n i ω ^ 2) μ ∧
        (∫ ω, X n i ω ^ 2 ∂μ) = v * (q n i : ℝ) ^ 2 :=
    rosenbaum_score_moments (μ := μ) (p := ⟨p, hp.1.le, hp.2.le⟩) (B := B n i)
      ⟨(hmeas n i hi).aemeasurable, hlaw n i hi⟩ (q n i)
  have hbound (n i : ℕ) (ω : Ω) : |X n i ω| ≤ (q n i : ℝ) := by
    have hb : |(if B n i ω then 1 else 0 : ℝ) - p| ≤ 1 := by
      rw [abs_le]
      split <;> constructor <;> linarith [hp.1, hp.2]
    dsimp only [X, g]
    rw [abs_mul, abs_of_nonneg (q n i).coe_nonneg]
    exact mul_le_of_le_one_right (q n i).coe_nonneg hb
  let Y := fun n i ω => X n i ω / Real.sqrt (v * R n)
  have hL : LindebergConditionTriangular Y μ :=
    rosenbaum_lindeberg μ q R hpos hv hmax X hbound
  have hvar : Tendsto (fun n => ∑ i ∈ range n, ∫ ω, Y n i ω ^ 2 ∂μ)
      atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    rw [one_pow]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hden : 0 < v * R n := mul_pos hv (hpos n hn)
    have hs : ∑ i ∈ range n, ∫ ω, X n i ω ^ 2 ∂μ = v * R n := by
      unfold R
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i hi => (hmom n i hi).2.2
    simp only [Y, div_pow, integral_div, ← sum_div, Real.sq_sqrt hden.le, hs]
    exact (div_self hden.ne').symm
  have hsum (n : ℕ) (ω : Ω) :
      (∑ i ∈ range n, Y n i ω) =
        ((∑ i ∈ range n, (q n i : ℝ) * (if B n i ω then 1 else 0)) -
          p * ∑ i ∈ range n, (q n i : ℝ)) / Real.sqrt (v * R n) := by
    simp only [Y, X, g, ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_comm _ p]
  intro f
  have h := lindeberg_feller_clt_triangular (μ := μ) Y
    (fun n => (hind n).comp
      (fun i b => g n i.val b / Real.sqrt (v * R n)) (fun _ => measurable_of_countable _))
    (fun n i hi => (measurable_of_countable
      (fun b => g n i b / Real.sqrt (v * R n))).comp (hmeas n i hi))
    (fun n i hi => by simp only [Y, integral_div, (hmom n i hi).1, zero_div])
    (fun n i hi => by
      simpa only [Y, div_pow] using (hmom n i hi).2.1.div_const (Real.sqrt (v * R n) ^ 2))
    1 one_pos hvar hL f
  have e : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
  rw [e] at h
  exact h.congr fun n =>
    congrArg (fun U : Ω → ℝ => ∫ x, f x ∂(μ.map U)) (funext (hsum n))

end ProbabilityTheory
