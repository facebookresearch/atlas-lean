/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.MartingaleDuality
import Mathlib.Tactic.NormNum

/-!
# Tests for martingale duality in optimal stopping

* A fair coin and two decision times: the reward is `1` at time `0`, and `3` or `0` at time `1`
  according to the coin, which is revealed at time `1`. The value is `3/2`, the martingale part of
  the envelope is `M*₁ = (3/2, -3/2)`, and `max (G₀ - M*₀, G₁ - M*₁) = 3/2` on both sides of the
  coin. The martingale `0` gives the larger bound `E[max (G₀, G₁)] = 2`.
* For any problem, the martingale `0` gives `E[S 0] ≤ E[max_{t ≤ N} G t]`, and the exact envelope
  as approximation makes the bound of the second theorem an equality.
* The factor `1` of the second theorem: with the reward `0`, a coin that shows `true` with
  probability `1/4`, and the approximation `Û₁ = 4` on `true` and `0` on `false`, the excess of
  the upper bound is `3/4` and the approximation error is `1`. In general, `Û₁ = c 1_A` with
  `P(A) = p` gives the excess `c p (1 - p)` against the error `c p`.
-/

open MeasureTheory Filter
open scoped NNReal

namespace MathlibExtTest.Probability.OptimalStopping.MartingaleDuality

/-! ### General consequences -/

section General

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝒢 : Filtration ℕ m0} {G : ℕ → Ω → ℝ} {N : ℕ}

/-- The martingale `0`: the value is at most the expected largest reward. -/
example (hG : StronglyAdapted 𝒢 G) (hint : ∀ k, Integrable (G k) μ) :
    ∫ ω, snellEnvelope 𝒢 μ G N 0 ω ∂μ ≤
      ∫ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t => G t ω) ∂μ := by
  have h := (snellEnvelope_martingale_duality (N := N) hG hint).1 0
    (martingale_zero (E := ℝ) 𝒢 μ).supermartingale
  simpa using h

/-- The exact envelope as approximation: the bound of the second theorem is an equality. -/
example (hG : StronglyAdapted 𝒢 G) (hint : ∀ k, Integrable (G k) μ) :
    ∫ ω, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t => G t ω -
      ∑ s ∈ Finset.range t, (snellEnvelope 𝒢 μ G N (s + 1) ω -
        μ[snellEnvelope 𝒢 μ G N (s + 1) | 𝒢 s] ω)) ∂μ =
      ∫ ω, snellEnvelope 𝒢 μ G N 0 ω ∂μ := by
  obtain ⟨-, h1, h2⟩ := snellEnvelope_dual_of_approx (N := N) (U := snellEnvelope 𝒢 μ G N) hG
    hint (fun k => stronglyMeasurable_snellEnvelope hG k) (integrable_snellEnvelope hint)
  simp only [sub_self, abs_zero, integral_zero, Finset.sum_const_zero, add_zero] at h2
  simp only [Finset.sum_apply, Pi.sub_apply] at h1 h2
  exact le_antisymm h2 h1

end General

/-! ### A coin -/

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := ⟨by simp [coin]; exact ENNReal.inv_two_add_inv_two⟩

theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f true + f false) / 2 := by
  simp [coin, integral_smul_nnreal_measure, integral_add_measure, Integrable.of_finite,
    NNReal.smul_def]
  ring

/-- Nothing is known at time `0`; the coin is revealed at time `1`. -/
def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, show j ≠ 0 by omega]
  le' _ := le_top

/-- The reward: `1` at time `0`, and `3` or `0` afterwards according to the coin. -/
def reward (n : ℕ) (ω : Bool) : ℝ := if n = 0 then 1 else if ω then 3 else 0

theorem reward_adapted : StronglyAdapted coinFiltration reward := by
  intro n
  by_cases hn : n = 0
  · subst hn
    have e : reward 0 = fun _ => 1 := funext fun ω => by simp [reward]
    rw [e]
    exact stronglyMeasurable_const
  · have e : (coinFiltration n : MeasurableSpace Bool) = ⊤ := by
      change (if n = 0 then ⊥ else ⊤ : MeasurableSpace Bool) = ⊤
      simp [hn]
    rw [e]
    exact (measurable_from_top (f := reward n)).stronglyMeasurable

theorem reward_integrable (k : ℕ) : Integrable (reward k) coin := Integrable.of_finite

/-- The envelope at time `1` is the reward, and at time `0` it is `max 1 (3/2) = 3/2`. -/
theorem snellEnvelope_coin :
    snellEnvelope coinFiltration coin reward 1 1 = reward 1 ∧
    coin[snellEnvelope coinFiltration coin reward 1 1 | coinFiltration 0] = (fun _ => 3 / 2) ∧
    snellEnvelope coinFiltration coin reward 1 0 = (fun _ => 3 / 2) := by
  have h1 : snellEnvelope coinFiltration coin reward 1 1 = reward 1 := snellEnvelope_of_le le_rfl
  have hc : coin[snellEnvelope coinFiltration coin reward 1 1 | coinFiltration 0] =
      fun _ => 3 / 2 := by
    rw [h1, show (coinFiltration 0 : MeasurableSpace Bool) = ⊥ from rfl, condExp_bot',
      integral_coin, probReal_univ, inv_one]
    funext ω
    norm_num [reward]
  refine ⟨h1, hc, ?_⟩
  rw [snellEnvelope_of_lt Nat.zero_lt_one, hc]
  funext ω
  norm_num [reward]

/-- The martingale part of the envelope is `M*₁ = (3/2, -3/2)`, and the dual bound is attained
on both sides of the coin: `max (G₀ - M*₀, G₁ - M*₁) = 3/2`. -/
example :
    (snellEnvelope coinFiltration coin reward 1 1 -
      coin[snellEnvelope coinFiltration coin reward 1 1 | coinFiltration 0]) =
        (fun ω => if ω then 3 / 2 else -3 / 2) ∧
    ∀ ω, (Finset.range 2).sup' Finset.nonempty_range_add_one (fun t => reward t ω -
      ∑ s ∈ Finset.range t, (snellEnvelope coinFiltration coin reward 1 (s + 1) -
        coin[snellEnvelope coinFiltration coin reward 1 (s + 1) | coinFiltration s]) ω) =
      3 / 2 := by
  obtain ⟨h1, hc, h0⟩ := snellEnvelope_coin
  refine ⟨?_, fun ω => ?_⟩
  · rw [hc, h1]
    funext ω
    cases ω <;> norm_num [reward]
  · have h := (snellEnvelope_martingale_duality (N := 1) reward_adapted reward_integrable).2.2 ω
    rw [h0] at h
    exact h

/-- The martingale `0` gives the bound `E[max (G₀, G₁)] = (3 + 1)/2 = 2`, larger than the value
`3/2`. -/
example : ∫ ω, (Finset.range 2).sup' Finset.nonempty_range_add_one (fun t => reward t ω) ∂coin
    = 2 := by
  rw [integral_coin]
  simp [Finset.sup'_insert, reward, Finset.range_add_one]
  norm_num

/-! ### The constant of the second theorem -/

/-- The maximum over the times `0` and `1`. -/
theorem sup'_range_two (h : ℕ → ℝ) :
    (Finset.range 2).sup' Finset.nonempty_range_add_one h = max (h 0) (h 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun t ht => ?_) (max_le
    (Finset.le_sup' h (by simp)) (Finset.le_sup' h (by simp)))
  rcases (show t = 0 ∨ t = 1 by simp at ht; omega) with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A coin that shows `true` with probability `1/4`. -/
noncomputable def biasedCoin : Measure Bool :=
  (4⁻¹ : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false

instance : IsProbabilityMeasure biasedCoin := ⟨by
  simp only [biasedCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, ENNReal.coe_eq_one]
  norm_num⟩

theorem integral_biasedCoin (f : Bool → ℝ) :
    ∫ ω, f ω ∂biasedCoin = f true / 4 + 3 * f false / 4 := by
  simp [biasedCoin, integral_add_measure, integral_smul_nnreal_measure, Integrable.of_finite,
    NNReal.smul_def]
  ring

/-- The approximation: `0` at time `0`, then `4` on `true` and `0` on `false`. -/
def approx (n : ℕ) (ω : Bool) : ℝ := if n = 0 then 0 else if ω then 4 else 0

theorem approx_adapted : StronglyAdapted coinFiltration approx := by
  intro n
  by_cases hn : n = 0
  · subst hn
    have e : approx 0 = fun _ => 0 := funext fun ω => by simp [approx]
    rw [e]
    exact stronglyMeasurable_const
  · have e : (coinFiltration n : MeasurableSpace Bool) = ⊤ := by
      change (if n = 0 then ⊥ else ⊤ : MeasurableSpace Bool) = ⊤
      simp [hn]
    rw [e]
    exact (measurable_from_top (f := approx n)).stronglyMeasurable

/-- With the reward `0` the value is `0`; with this approximation the upper bound of the second
theorem is `3/4` and the approximation error is `1`, so the excess `3/4` is close to the bound
`1` (a factor `2` would allow `2`). -/
example :
    (∫ ω, snellEnvelope coinFiltration biasedCoin (fun _ _ => 0) 1 0 ω ∂biasedCoin) = 0 ∧
    ∫ ω, (Finset.range 2).sup' Finset.nonempty_range_add_one (fun t => (0 : ℝ) -
      (∑ s ∈ Finset.range t, (approx (s + 1) - biasedCoin[approx (s + 1) | coinFiltration s])) ω)
        ∂biasedCoin = 3 / 4 ∧
    ∫ ω, |approx 1 ω - snellEnvelope coinFiltration biasedCoin (fun _ _ => 0) 1 1 ω|
        ∂biasedCoin = 1 ∧
    (3 / 4 : ℝ) ≤ 0 + 1 := by
  have hS1 : snellEnvelope coinFiltration biasedCoin (fun _ _ => (0 : ℝ)) 1 1 = fun _ => 0 :=
    snellEnvelope_of_le le_rfl
  have hS0 : snellEnvelope coinFiltration biasedCoin (fun _ _ => (0 : ℝ)) 1 0 = fun _ => 0 := by
    rw [snellEnvelope_of_lt Nat.zero_lt_one, hS1, show (fun _ : Bool => (0 : ℝ)) = 0 from rfl,
      condExp_zero]
    funext ω
    simp
  have hc : biasedCoin[approx 1 | coinFiltration 0] = fun _ => 1 := by
    rw [show (coinFiltration 0 : MeasurableSpace Bool) = ⊥ from rfl, condExp_bot',
      integral_biasedCoin, probReal_univ, inv_one]
    funext ω
    norm_num [approx]
  refine ⟨by rw [hS0]; simp, ?_, by rw [hS1, integral_biasedCoin]; norm_num [approx],
    by norm_num⟩
  rw [integral_biasedCoin, sup'_range_two, sup'_range_two]
  simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_range_one, zero_add, hc]
  norm_num [approx]

end MathlibExtTest.Probability.OptimalStopping.MartingaleDuality
