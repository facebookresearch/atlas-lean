/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.WinRateAndDivergence
import CSLibExt.MachineLearning.BestOfN
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Tests for the win rate of a policy close to its reference

* One answer: every win rate is `1/2` (total variation `0`).
* Equal laws: the divergence bound gives the win rate `1/2`.
* Rock, paper, scissors with a uniform reference: every answer beats the reference with
  probability `1/2`, so every policy has win rate `1/2`.
* Two answers in an order, `p = (1, 0)` and `q = (1/2, 1/2)`: win rate `3/4`, divergence `log 2`,
  and the bound `|3/4 - 1/2| ≤ √(log 2 / 6)`.
* The numbers of the reading: divergence `0.1` or `0.01`, a win rate of `90%`, the best of two
  answers, total variation `0.1` and the attained value `7/8` at `t = 1/2`.
* For `c = 7` there is an example with divergence below `7 (W - 1/2)²`.
-/

open Cslib.MachineLearning.PreferenceGame
open Cslib.MachineLearning.PreferenceGame.WinRateAndDivergence
open MeasureTheory InformationTheory

namespace CSLibExtTest.MachineLearning.PreferenceGames.WinRateAndDivergence

/-! ### One answer and equal laws -/

-- With one answer, every win rate is `1/2`: the two laws are at total variation distance `0`.
example (s : Unit → Unit → ℝ) (hs0 : ∀ x y, 0 ≤ s x y) (hs : ∀ x y, s x y + s y x = 1)
    (p q : PMF Unit) : preference s p q = 1 / 2 := by
  have hp := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  have hq := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one q
  rw [Fintype.sum_unique] at hp hq
  have h := (win_rate_and_total_variation hs0 hs p q).2.2.2.2
  have ht : MathlibExt.Probability.MarkovMixing.tvDist (fun x ↦ (p x).toReal)
      (fun x ↦ (q x).toReal) = 0 := by
    rw [MathlibExt.Probability.MarkovMixing.tvDist, Fintype.sum_unique]
    simp [hp, hq]
  simp only [ht] at h
  norm_num at h
  linarith

-- Equal laws have win rate `1/2`: the divergence bound with `κ = 0`.
example {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (s : Y → Y → ℝ) (hs0 : ∀ x y, 0 ≤ s x y) (hs : ∀ x y, s x y + s y x = 1) (p : PMF Y) :
    preference s p p = 1 / 2 := by
  have h := (win_rate_and_divergence hs0 hs p p).2 0 (Or.inl (by simp [klDiv_self]))
  norm_num at h
  linarith

/-! ### Rock, paper, scissors -/

-- The cyclic judge on three answers: `x + 1` beats `x`, ties count one half.
noncomputable def rps (x y : Fin 3) : ℝ := if x = y then 1 / 2 else if y = x + 1 then 0 else 1

-- The uniform law on three answers.
noncomputable def uniform3 : PMF (Fin 3) :=
  PMF.ofFintype (fun _ ↦ 3⁻¹) (by
    rw [Fin.sum_univ_three, show (3⁻¹ + 3⁻¹ + 3⁻¹ : ENNReal) = 3 * 3⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem rps_spec : (∀ x y, 0 ≤ rps x y) ∧ ∀ x y, rps x y + rps y x = 1 := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> fin_cases x <;> fin_cases y <;> norm_num [rps]

theorem uniform3_toReal (x : Fin 3) : (uniform3 x).toReal = 1 / 3 := by
  simp [uniform3]

-- Against the uniform reference every answer of the cycle wins with probability `1/2`.
theorem rps_score (x : Fin 3) : preferenceAgainst rps uniform3 x = 1 / 2 := by
  unfold preferenceAgainst
  simp only [uniform3_toReal, Fin.sum_univ_three]
  fin_cases x <;> norm_num [rps]

-- The mean score under the reference is `1/2`, as the first theorem says.
example : ∑ x, (uniform3 x).toReal * preferenceAgainst rps uniform3 x = 1 / 2 :=
  (score_against_reference rps_spec.1 rps_spec.2 uniform3).2.1

-- Hence every policy has win rate `1/2` against the uniform reference.
example (p : PMF (Fin 3)) : preference rps p uniform3 = 1 / 2 := by
  unfold preference
  simp only [rps_score, ← Finset.sum_mul,
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p, one_mul]

/-! ### Two answers in an order -/

-- The law `(1, 0)`.
noncomputable def sure0 : PMF (Fin 2) :=
  PMF.ofFintype ![1, 0] (by simp [Fin.sum_univ_two])

-- The law `(1/2, 1/2)`.
noncomputable def half2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

theorem sure0_toReal : (sure0 0).toReal = 1 ∧ (sure0 1).toReal = 0 := by
  simp [sure0]

theorem half2_toReal (x : Fin 2) : (half2 x).toReal = 1 / 2 := by
  simp [half2]

-- The answer `0` is above the answer `1`: the win rate of `(1, 0)` against `(1/2, 1/2)` is `3/4`.
theorem two_answers_win_rate : preference (scorePreference ![1, 0]) sure0 half2 = 3 / 4 := by
  unfold preference preferenceAgainst
  simp only [Fin.sum_univ_two, half2_toReal, sure0_toReal.1, sure0_toReal.2, scorePreference,
    Cslib.MachineLearning.RankRewards.credit]
  norm_num

-- The divergence of `(1, 0)` from `(1/2, 1/2)` is `log 2`.
theorem two_answers_divergence :
    klDiv sure0.toMeasure half2.toMeasure = ENNReal.ofReal (Real.log 2) := by
  have hpq : ∀ a, half2 a = 0 → sure0 a = 0 := fun a ha ↦ by
    have := half2_toReal a
    rw [ha, ENNReal.toReal_zero] at this
    norm_num at this
  have hne := klDiv_ne_top (toMeasure_absolutelyContinuous hpq)
    (Integrable.of_finite (f := llr sure0.toMeasure half2.toMeasure))
  rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_toMeasure hpq, Fin.sum_univ_two,
    half2_toReal, half2_toReal, sure0_toReal.1, sure0_toReal.2]
  norm_num

-- The bound: `|3/4 - 1/2| ≤ √(log 2 / 6) ≈ 0.340`.
example : |(3 / 4 : ℝ) - 1 / 2| ≤ √(Real.log 2 / 6) := by
  have h := (win_rate_and_divergence (scorePreference_spec ![1, 0]).1
    (scorePreference_spec ![1, 0]).2 sure0 half2).2 (Real.log 2)
    (Or.inl two_answers_divergence.le)
  rwa [two_answers_win_rate] at h

/-! ### The numbers of the reading -/

section Reading

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y) (hs : ∀ x y, s x y + s y x = 1) (p q : PMF Y)

include hs0 hs

-- Within divergence `0.1` nat (in either direction) the win rate is below `0.63`.
example (h : klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal (1 / 10) ∨
    klDiv q.toMeasure p.toMeasure ≤ ENNReal.ofReal (1 / 10)) :
    preference s p q < 63 / 100 := by
  have h1 := (win_rate_and_divergence hs0 hs p q).2 _ h
  have h2 : √((1 / 10 : ℝ) / 6) < 13 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [(abs_lt.1 (h1.trans_lt h2)).2]

-- Within divergence `0.01` nat the win rate is below `0.541`.
example (h : klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal (1 / 100) ∨
    klDiv q.toMeasure p.toMeasure ≤ ENNReal.ofReal (1 / 100)) :
    preference s p q < 541 / 1000 := by
  have h1 := (win_rate_and_divergence hs0 hs p q).2 _ h
  have h2 : √((1 / 100 : ℝ) / 6) < 41 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [(abs_lt.1 (h1.trans_lt h2)).2]

-- A win rate of `90%` needs a divergence of at least `0.96` nat, in both directions.
example (h : 9 / 10 ≤ preference s p q) :
    ENNReal.ofReal (96 / 100) ≤ klDiv p.toMeasure q.toMeasure ∧
      ENNReal.ofReal (96 / 100) ≤ klDiv q.toMeasure p.toMeasure := by
  have h1 := (win_rate_and_divergence hs0 hs p q).1
  have h2 : ENNReal.ofReal (96 / 100) ≤ ENNReal.ofReal (6 * (preference s p q - 1 / 2) ^ 2) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  exact ⟨(h2.trans h1).trans (min_le_left _ _), (h2.trans h1).trans (min_le_right _ _)⟩

-- Within divergence `log 2 - 1/2` the win rate is below `0.6795`.
theorem win_rate_lt_of_klDiv_le (h : klDiv p.toMeasure q.toMeasure ≤
    ENNReal.ofReal (Real.log 2 - 1 / 2)) : preference s p q < 6795 / 10000 := by
  have h1 := (win_rate_and_divergence hs0 hs p q).2 _ (Or.inl h)
  have h2 : √((Real.log 2 - 1 / 2) / 6) < 1795 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.log_two_lt_d9]
  linarith [(abs_lt.1 (h1.trans_lt h2)).2]

-- At total variation distance `0.1` the win rate is at most `0.595`.
example (h : MathlibExt.Probability.MarkovMixing.tvDist (fun x ↦ (p x).toReal)
    (fun x ↦ (q x).toReal) = 1 / 10) : preference s p q ≤ 595 / 1000 := by
  have h1 := (win_rate_and_total_variation hs0 hs p q).2.2.2.2
  simp only [h] at h1
  linarith [(abs_le.1 h1).2]

end Reading

-- The best of two answers of a law `μ`, ranked by a score `r`, against `μ` itself: the
-- divergence bound `log 2 - 1/2` gives a win rate below `0.6795` for every preference function.
example {Y : Type*} [Fintype Y] [LinearOrder Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : PMF Y) (r : Y → ℝ) (s : Y → Y → ℝ) (hs0 : ∀ x y, 0 ≤ s x y)
    (hs : ∀ x y, s x y + s y x = 1) :
    preference s (Cslib.MachineLearning.BestOfN.bestOfN μ r 2) μ < 6795 / 10000 := by
  have h := Cslib.MachineLearning.BestOfN.klDiv_bestOfN_le μ r (n := 2)
  refine win_rate_lt_of_klDiv_le hs0 hs _ _ (h.trans_eq ?_)
  congr 1
  norm_num

-- At `t = 1/2` the attained win rate is `7/8`.
example : ∃ p q : PMF (Fin 3),
    MathlibExt.Probability.MarkovMixing.tvDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) =
      1 / 2 ∧ preference (scorePreference ![2, 1, 0]) p q = 7 / 8 := by
  obtain ⟨p, q, -, -, htv, hW⟩ := total_variation_bound_attained (1 / 2) (by norm_num) (by norm_num)
  exact ⟨p, q, htv, by rw [hW]; norm_num⟩

-- At `t = 1/10` the value `0.595` is reached.
example : ∃ p q : PMF (Fin 3),
    MathlibExt.Probability.MarkovMixing.tvDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) =
      1 / 10 ∧ preference (scorePreference ![2, 1, 0]) p q = 595 / 1000 := by
  obtain ⟨p, q, -, -, htv, hW⟩ :=
    total_variation_bound_attained (1 / 10) (by norm_num) (by norm_num)
  exact ⟨p, q, htv, by rw [hW]; norm_num⟩

/-! ### The constant six -/

-- For `c = 7` there are laws whose divergence is below `7 (W - 1/2)²`.
example : ∃ (n : ℕ) (p q : PMF (Fin n)), klDiv p.toMeasure q.toMeasure <
    ENNReal.ofReal (7 * (preference (scorePreference fun k : Fin n ↦ (k : ℝ)) p q - 1 / 2) ^ 2) :=
  six_is_the_best_constant 7 (by norm_num)

/-! ### The score against a reference -/

-- Against `(1/2, 1/2)` with the answer `0` above `1`, the scores are `3/4` and `1/4`; the
-- exponential bound of the first theorem at `λ = 1`.
example : ∑ x, (half2 x).toReal * Real.exp (1 * (preferenceAgainst (scorePreference ![1, 0])
    half2 x - 1 / 2)) ≤ Real.exp (1 ^ 2 / 24) :=
  (score_against_reference (scorePreference_spec ![1, 0]).1 (scorePreference_spec ![1, 0]).2
    half2).2.2.2.2 1

-- The stop-loss bound at `t = 1/2` for the same scores: `(1/2) (3/4 - 1/2) = 1/8 ≤ 1/8`.
example : ∑ x, (half2 x).toReal * max (preferenceAgainst (scorePreference ![1, 0]) half2 x - 1 / 2)
    0 ≤ (1 - 1 / 2) ^ 2 / 2 :=
  (score_against_reference (scorePreference_spec ![1, 0]).1 (scorePreference_spec ![1, 0]).2
    half2).2.2.1 (1 / 2)

end CSLibExtTest.MachineLearning.PreferenceGames.WinRateAndDivergence
