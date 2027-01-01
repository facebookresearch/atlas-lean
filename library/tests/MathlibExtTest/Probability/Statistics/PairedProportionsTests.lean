/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.PairedProportions
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Two proportions on the same questions: tests

* Two copies of one model: the difference of the shares has the mean `0` and the variance `0`.
* Models right on different questions: the same questions give twice the variance of separate
  questions.
* Independent answers with accuracies `1/2`: the same and separate questions give the same
  variance.
* One question: the variance is `d - (a - b) ^ 2`, here `299/10000`.
* The example: `5980` questions given to both and `95580` pairs of separate questions make the
  probability that the worse model looks at least as good at most `1/20`.
* The factorization at the table of two questions, one won by each model.
* Uniform independent questions satisfy the hypotheses of the conditional binomial law.
-/

namespace MathlibExtTest.Probability.Statistics.PairedProportionsTests

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability
  MathlibExt.Probability.Statistics.PairedProportions

-- The law of the example: both right `59/100`, only `A` `2/100`, only `B` `1/100`.
@[nolint docBlame]
noncomputable def exampleLaw : Bool × Bool → ℝ := fun c => if c = (true, true) then 59 / 100
  else if c = (true, false) then 2 / 100 else if c = (false, true) then 1 / 100 else 38 / 100

-- The weights of the example are nonnegative.
theorem exampleLaw_nonneg : ∀ c, 0 ≤ exampleLaw c := by
  intro c
  simp only [exampleLaw]
  split_ifs <;> norm_num

-- The weights of the example sum to one.
theorem exampleLaw_sum : ∑ c, exampleLaw c = 1 := by
  simp only [exampleLaw, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

/-! ### Two copies of one model -/

-- Two copies of one model never differ: the difference has the mean `0` and the variance `0`.
example (N : ℕ) (hN : 0 < N) :
    let q : Bool × Bool → ℝ := fun c => if c = (true, true) then 1 / 2
      else if c = (false, false) then 1 / 2 else 0
    expectation (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) = 0 ∧
      variance (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) = 0 := by
  intro q
  have hq : ∑ c, q c = 1 := by
    simp only [q, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  obtain ⟨h1, h2, -, -⟩ := scoreGap_mean_variance q hq N
  refine ⟨?_, ?_⟩
  · rw [h1 hN]
    norm_num [q]
  · rw [h2]
    norm_num [q]

/-! ### Independent answers -/

-- Models right on different questions: the same questions give the variance `1/N`, twice the
-- `1/(2N)` of separate questions.
example (N : ℕ) :
    let q : Bool × Bool → ℝ := fun c => if c = (true, false) then 1 / 2
      else if c = (false, true) then 1 / 2 else 0
    variance (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) = 1 / N ∧
      variance (fun ω : Fin N → Bool × Bool => ∏ i, separateLaw q (ω i)) (scoreGap N) =
        1 / (2 * N) := by
  intro q
  have hq : ∑ c, q c = 1 := by
    simp only [q, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  obtain ⟨-, h2, h3, -⟩ := scoreGap_mean_variance q hq N
  refine ⟨?_, ?_⟩
  · rw [h2]
    norm_num [q]
  · rw [h3]
    norm_num [q]
    ring

-- Independent answers with accuracies `1/2`: same and separate questions give the same variance.
example (N : ℕ) :
    variance (fun ω : Fin N → Bool × Bool => ∏ i, separateLaw (fun _ => 1 / 4) (ω i))
        (scoreGap N) -
      variance (fun ω : Fin N → Bool × Bool => ∏ i, (fun _ => (1 : ℝ) / 4) (ω i))
        (scoreGap N) = 0 := by
  have hq : ∑ c : Bool × Bool, (fun _ => (1 : ℝ) / 4) c = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  rw [(scoreGap_mean_variance _ hq N).2.2.2]
  norm_num

/-! ### One question -/

-- With one question the variance is `d - (a - b) ^ 2`.
example : variance (fun ω : Fin 1 → Bool × Bool => ∏ i, exampleLaw (ω i)) (scoreGap 1) =
    299 / 10000 :=
  (scoreGap_example 1).1.trans (by norm_num)

/-! ### How many questions -/

-- `5980` questions given to both models suffice for the error probability `1/20`.
example : prob (fun ω : Fin 5980 → Bool × Bool => ∏ i, exampleLaw (ω i))
    {ω | scoreGap 5980 ω ≤ 0} ≤ 1 / 20 :=
  prob_scoreGap_nonpos_le exampleLaw exampleLaw_nonneg exampleLaw_sum
    (by norm_num [exampleLaw]) (by norm_num) (by norm_num) (by norm_num [exampleLaw])

-- With separate questions the same bound needs `95580` pairs.
example : prob (fun ω : Fin 95580 → Bool × Bool => ∏ i, separateLaw exampleLaw (ω i))
    {ω | scoreGap 95580 ω ≤ 0} ≤ 1 / 20 := by
  refine prob_scoreGap_nonpos_le (separateLaw exampleLaw) (fun c => ?_) ?_ ?_ (by norm_num)
    (by norm_num) ?_
  · rcases c with ⟨_ | _, _ | _⟩ <;> norm_num [separateLaw, exampleLaw]
  · simp only [separateLaw, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true]
    ring
  · norm_num [separateLaw, exampleLaw]
  · norm_num [separateLaw, exampleLaw]

/-! ### The factorization -/

-- Two questions, one won by each model: the weight `2 q₁₀ q₀₁` is `d ^ 2` times
-- `2 (q₁₀ / d) (q₀₁ / d)`.
example : multinomialReal 2 exampleLaw (fun c => if c = (true, false) ∨ c = (false, true) then 1
      else 0) =
    multinomialReal 2 ![59 / 100, 3 / 100, 38 / 100] ![0, 2, 0] * (2 * (2 / 3) * (1 / 3)) := by
  have h := multinomialReal_eq_mul_binomial exampleLaw (by norm_num [exampleLaw]) 2
    (fun c => if c = (true, false) ∨ c = (false, true) then 1 else 0)
  rw [h]
  norm_num [exampleLaw]

/-! ### The conditional law on independent uniform questions -/

-- Uniform independent questions: given one differing question among one, `A` wins it with
-- probability `1/2`.
example : let P : Measure (ℕ → Bool × Bool) :=
      Measure.infinitePi fun _ => (PMF.uniformFintype (Bool × Bool)).toMeasure
    (P[|{ω | #{k ∈ range 1 | ω k = (true, false)} + #{k ∈ range 1 | ω k = (false, true)} = 1}]).real
      {ω | #{k ∈ range 1 | ω k = (true, false)} = 1} = 1 / 2 := by
  intro P
  have hX : ∀ k c, P.real {ω | ω k = c} = (fun _ => (1 : ℝ) / 4) c := by
    intro k c
    have : {ω : ℕ → Bool × Bool | ω k = c} = (fun ω => ω k) ⁻¹' {c} := rfl
    rw [this, ← map_measureReal_apply (measurable_pi_apply k) (measurableSet_singleton c),
      Measure.infinitePi_map_eval]
    simp [measureReal_def, PMF.uniformFintype_apply]
  have hind : iIndepFun (fun k (ω : ℕ → Bool × Bool) => ω k) P :=
    iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hm : P {ω | #{k ∈ range 1 | ω k = (true, false)} +
      #{k ∈ range 1 | ω k = (false, true)} = 1} ≠ 0 := by
    intro h0
    have hsub : {ω : ℕ → Bool × Bool | ω 0 = (true, false)} ⊆
        {ω | #{k ∈ range 1 | ω k = (true, false)} + #{k ∈ range 1 | ω k = (false, true)} = 1} := by
      intro ω (hω : ω 0 = (true, false))
      show #{k ∈ range 1 | ω k = (true, false)} + #{k ∈ range 1 | ω k = (false, true)} = 1
      simp [range_one, filter_singleton, hω]
    have h1 := measure_mono_null hsub h0
    have h2 := hX 0 (true, false)
    rw [measureReal_def, h1] at h2
    norm_num at h2
  have := cond_wins_binomial (fun k => measurable_pi_apply k) hind hX hm 1
  rw [this]
  norm_num

end MathlibExtTest.Probability.Statistics.PairedProportionsTests
