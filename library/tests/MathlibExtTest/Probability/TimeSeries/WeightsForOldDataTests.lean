/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TimeSeries.WeightsForOldData
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tests for weights for old data

* `present_only`: the window of one observation, the exponential weights with `b = 0` and the
  linear weights with `n = 1` are the same weights, of mean age `0` and sum of squares `1`.
* `ninety_percent`: the exponential weights with `b = 9/10` and the window of `19` observations
  both have mean age `9` and sum of squares `1/19`.
* `linear_n4`: the linear weights with `n = 4` have mean age `1` and sum of squares `3/10`,
  against `1/3` for the window of `3` observations of the same mean age, and `3/10` is at least
  the bound `8/27`.
* `largest_error`: for finitely many observations, the mean squared error is at most
  `δ²L² + s² ∑ w²`, with equality for `θ_k = δk`, which for `δ ≥ 0` moves at full speed in one
  direction.
* `two_coins`: two fair signs on `4` equally likely outcomes are uncorrelated noises of
  variance `1`; the window of two observations of `θ_k = k` has the mean squared error `3/4`.
-/

open Finset MeasureTheory Filter MathlibExt.Probability.TimeSeries.WeightsForOldData
open scoped ENNReal

namespace MathlibExtTest.Probability.TimeSeries.WeightsForOldDataTests

theorem present_only :
    windowWeights 1 = exponentialWeights 0 ∧ windowWeights 1 = linearWeights 1 ∧
    meanAge (windowWeights 1) = 0 ∧ ∑' k, windowWeights 1 k ^ 2 = 1 := by
  obtain ⟨_, h2, h3, _⟩ := window_and_exponential.1 (show 1 ≤ 1 from le_rfl)
  refine ⟨funext fun k => ?_, funext fun k => ?_, by rw [h2]; norm_num, by rw [h3]; norm_num⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [windowWeights, exponentialWeights]
    · simp [windowWeights, exponentialWeights, show ¬ k < 1 by omega, zero_pow (by omega : k ≠ 0)]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [windowWeights, linearWeights]
      norm_num
    · simp [windowWeights, linearWeights, show ¬ k < 1 by omega]

theorem ninety_percent :
    meanAge (exponentialWeights (9 / 10)) = 9 ∧ ∑' k, exponentialWeights (9 / 10) k ^ 2 = 1 / 19 ∧
    meanAge (windowWeights 19) = 9 ∧ ∑' k, windowWeights 19 k ^ 2 = 1 / 19 := by
  obtain ⟨_, _, e3, e4, _⟩ := window_and_exponential.2.1 (show (0 : ℝ) ≤ 9 / 10 by norm_num)
    (show (9 / 10 : ℝ) < 1 by norm_num)
  obtain ⟨_, w2, w3, _⟩ := window_and_exponential.1 (show 1 ≤ 19 by norm_num)
  rw [e3, e4, w2, w3]
  norm_num

theorem linear_n4 :
    meanAge (linearWeights 4) = 1 ∧ ∑' k, linearWeights 4 k ^ 2 = 3 / 10 ∧
    meanAge (windowWeights 3) = 1 ∧ ∑' k, windowWeights 3 k ^ 2 = 1 / 3 ∧
    8 / (9 * (2 * meanAge (linearWeights 4) + 1)) ≤ ∑' k, linearWeights 4 k ^ 2 := by
  obtain ⟨_, l2, l3⟩ := linear_weights_best.1 (show 1 ≤ 4 by norm_num)
  obtain ⟨_, w2, w3, _⟩ := window_and_exponential.1 (show 1 ≤ 3 by norm_num)
  refine ⟨by rw [l2]; norm_num, by rw [l3]; norm_num, by rw [w2]; norm_num, by rw [w3]; norm_num,
    ?_⟩
  rw [l2, l3]
  norm_num

theorem largest_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} {w : ℕ → ℝ} {δ s : ℝ} (ε : ℕ → Ω → ℝ) (hw0 : ∀ k < N, 0 ≤ w k)
    (hw1 : ∑ k ∈ range N, w k = 1) (hi : ∀ k < N, Integrable (ε k) μ)
    (hii : ∀ j < N, ∀ k < N, Integrable (fun ω => ε j ω * ε k ω) μ)
    (h0 : ∀ k < N, ∫ ω, ε k ω ∂μ = 0)
    (h2 : ∀ j < N, ∀ k < N, ∫ ω, ε j ω * ε k ω ∂μ = if j = k then s ^ 2 else 0) :
    (∀ θ : ℕ → ℝ, (∀ k, |θ (k + 1) - θ k| ≤ δ) →
      ∫ ω, (∑ k ∈ range N, w k * (θ k + ε k ω) - θ 0) ^ 2 ∂μ ≤
        δ ^ 2 * (∑ k ∈ range N, (k : ℝ) * w k) ^ 2 + s ^ 2 * ∑ k ∈ range N, w k ^ 2) ∧
    ∫ ω, (∑ k ∈ range N, w k * (δ * k + ε k ω) - δ * (0 : ℕ)) ^ 2 ∂μ =
      δ ^ 2 * (∑ k ∈ range N, (k : ℝ) * w k) ^ 2 + s ^ 2 * ∑ k ∈ range N, w k ^ 2 := by
  obtain ⟨b1, b2, b3, _⟩ := worst_mean_squared_error (Ω := Ω) (N := N) (w := w) (δ := δ)
  refine ⟨fun θ hθ => ?_, ?_⟩
  · rw [b3 μ ε s hi hii h0 h2 θ]
    have h := b1 hw0 hw1 θ hθ
    have hsq : (∑ k ∈ range N, w k * θ k - θ 0) ^ 2 ≤ (δ * ∑ k ∈ range N, (k : ℝ) * w k) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (∑ k ∈ range N, w k * θ k - θ 0)])
        (le_trans (le_abs_self _) h)
    nlinarith
  · rw [b3 μ ε s hi hii h0 h2 (fun k => δ * k)]
    have h' : ∑ k ∈ range N, w k * (δ * k) - δ * ((0 : ℕ) : ℝ) =
        δ * ∑ k ∈ range N, (k : ℝ) * w k := by
      simpa using b2 hw1 0
    rw [h']
    ring

-- `4` equally likely outcomes.
noncomputable def coins : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure coins :=
  ⟨by simp [coins, Measure.count_univ, ENNReal.inv_mul_cancel]⟩

theorem coins_single (x : Bool × Bool) : coins.real {x} = 1 / 4 := by
  simp [coins, Measure.real]

-- Two fair signs, and no noise from age `2` on.
noncomputable def signs (k : ℕ) (x : Bool × Bool) : ℝ :=
  if k = 0 then (if x.1 then 1 else -1) else if k = 1 then (if x.2 then 1 else -1) else 0

theorem two_coins :
    (∀ k < 2, ∫ x, signs k x ∂coins = 0) ∧
    (∀ j < 2, ∀ k < 2, ∫ x, signs j x * signs k x ∂coins = if j = k then 1 ^ 2 else 0) ∧
    ∫ x, (∑ k ∈ range 2, windowWeights 2 k * ((k : ℝ) + signs k x) - (0 : ℕ)) ^ 2 ∂coins =
      3 / 4 := by
  have hint : ∀ f : Bool × Bool → ℝ, Integrable f coins := fun f => Integrable.of_finite
  have h0 : ∀ k < 2, ∫ x, signs k x ∂coins = 0 := by
    intro k hk
    rw [integral_fintype (hint _)]
    interval_cases k <;> simp [coins_single, signs, Fintype.sum_prod_type]
  have h2 : ∀ j < 2, ∀ k < 2, ∫ x, signs j x * signs k x ∂coins = if j = k then 1 ^ 2 else 0 := by
    intro j hj k hk
    rw [integral_fintype (hint _)]
    interval_cases j <;> interval_cases k <;> simp [coins_single, signs, Fintype.sum_prod_type] <;>
      norm_num
  refine ⟨h0, h2, ?_⟩
  have h := (worst_mean_squared_error (Ω := Bool × Bool) (N := 2) (w := windowWeights 2)
    (δ := 0)).2.2.1 coins signs 1 (fun k _ => hint _) (fun j _ k _ => hint _) h0 h2
    (fun k => (k : ℝ))
  rw [h]
  simp [windowWeights, sum_range_succ]
  norm_num

end MathlibExtTest.Probability.TimeSeries.WeightsForOldDataTests
