/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecificLimits.DiscountedGeometricSum
public import MathlibExt.GameTheory.DiscountedRepeatedGame
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exercises on normalized discounted values of payoff streams, using
`MathlibExt.DiscountedSum.discountedValue` and `MathlibExt.GameTheory.DiscountedRepeatedGame`.
The normalized value of a stream `r` at the discount factor `δ` is
`(1 - δ) * discountedValue δ r`, the form used by `DiscountedRepeatedGame.value`.

* For `0 ≤ δ < 1`: the alternating stream `5, 0, 5, 0, …` is worth `5 / (1 + δ)`, the shifted
  stream `0, 5, 0, 5, …` is worth `5 δ / (1 + δ)`, and the stream `5, 1, 1, …` is worth `5 - 4 δ`.
  The Bellman decomposition of the first stream is checked through its one-period shift.
* At `δ = 0` the normalized value of any stream is its first payoff. The discount factor `δ = 1`
  is excluded: the constant stream `3, 3, …` has no convergent discounted series there, and the
  normalization factor `1 - δ` makes the expression `0`, while the value is `3` for every
  `0 ≤ δ < 1`.
* The prefix bound `DiscountedRepeatedGame.abs_value_sub_le_of_prefix` is attained: in a
  one-player game, two pure profiles whose realized payoffs agree before date `n` and are `M` and
  `-M` from date `n` on have normalized values exactly `2 M δ ^ n` apart.

Source: M. Osborne and A. Rubinstein, *A Course in Game Theory* (MIT Press, 1994), §8.3,
Definition 137.1 and the discounting criterion. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.DiscountedStreamExercises

open MathlibExt.DiscountedSum MathlibExt.GameTheory MathlibExt.GameTheory.DiscountedRepeatedGame

/-- First-period decomposition of a bounded stream at `0 ≤ δ < 1`: the discounted value is the
first payoff plus `δ` times the discounted value of the stream shifted by one period. -/
theorem discountedValue_eq_head_add {δ M : ℝ} {r : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hb : ∀ t, |r t| ≤ M) :
    discountedValue δ r = r 0 + δ * discountedValue δ (fun t => r (t + 1)) := by
  have hs := summable_discounted h0 h1 hb
  unfold discountedValue
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul]
  congr 1
  refine tsum_congr fun t => ?_
  ring

/-- A bounded stream of period two at `0 ≤ δ < 1` has discounted value
`(r 0 + δ * r 1) / (1 - δ ^ 2)`. -/
theorem discountedValue_of_period_two {δ M : ℝ} {r : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hb : ∀ t, |r t| ≤ M) (hper : ∀ t, r (t + 2) = r t) :
    discountedValue δ r = (r 0 + δ * r 1) / (1 - δ ^ 2) := by
  have e1 := discountedValue_eq_head_add h0 h1 hb
  have e2 := discountedValue_eq_head_add (r := fun t => r (t + 1)) h0 h1 fun t => hb (t + 1)
  have e3 : (fun t => r (t + 1 + 1)) = r := funext hper
  simp only [e3, zero_add] at e2
  have hpos : 0 < 1 - δ ^ 2 := by nlinarith
  rw [eq_div_iff hpos.ne']
  linear_combination e1 + δ * e2

/-- The alternating stream `5, 0, 5, 0, …`. -/
def fiveZero : ℕ → ℝ := fun t => if Even t then 5 else 0

/-- The alternating stream `0, 5, 0, 5, …`. -/
def zeroFive : ℕ → ℝ := fun t => if Even t then 0 else 5

/-- The stream `5, 1, 1, 1, …`. -/
def fiveThenOnes : ℕ → ℝ := fun t => if t = 0 then 5 else 1

theorem fiveZero_bound (t : ℕ) : |fiveZero t| ≤ 5 := by
  unfold fiveZero
  split_ifs <;> norm_num

theorem zeroFive_bound (t : ℕ) : |zeroFive t| ≤ 5 := by
  unfold zeroFive
  split_ifs <;> norm_num

theorem fiveThenOnes_bound (t : ℕ) : |fiveThenOnes t| ≤ 5 := by
  unfold fiveThenOnes
  split_ifs <;> norm_num

/-- The stream `0, 5, 0, 5, …` is the stream `5, 0, 5, 0, …` shifted by one period. -/
theorem fiveZero_shift : (fun t => fiveZero (t + 1)) = zeroFive := by
  funext t
  by_cases h : Even t <;> simp [fiveZero, zeroFive, Nat.even_add_one, h]

/-- **E9.1 (a).** For `0 ≤ δ < 1`, the normalized value of `5, 0, 5, 0, …` is `5 / (1 + δ)`. -/
theorem fiveZero_value {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (1 - δ) * discountedValue δ fiveZero = 5 / (1 + δ) := by
  rw [discountedValue_of_period_two h0 h1 fiveZero_bound
    (fun t => by simp [fiveZero, Nat.even_add_one])]
  have ha : (1 - δ) ≠ 0 := by linarith
  have hb : (1 + δ) ≠ 0 := by linarith
  have hsq : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
  simp only [fiveZero, Even.zero, Nat.not_even_one, ↓reduceIte, hsq]
  field_simp
  ring

/-- **E9.1 (b).** For `0 ≤ δ < 1`, the normalized value of `0, 5, 0, 5, …` is
`5 δ / (1 + δ)`. -/
theorem zeroFive_value {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (1 - δ) * discountedValue δ zeroFive = 5 * δ / (1 + δ) := by
  rw [discountedValue_of_period_two h0 h1 zeroFive_bound
    (fun t => by simp [zeroFive, Nat.even_add_one])]
  have ha : (1 - δ) ≠ 0 := by linarith
  have hb : (1 + δ) ≠ 0 := by linarith
  have hsq : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
  simp only [zeroFive, Even.zero, Nat.not_even_one, ↓reduceIte, hsq]
  field_simp
  ring

/-- **E9.1, Bellman decomposition of (a).** For `0 ≤ δ < 1`, the normalized value of
`5, 0, 5, 0, …` is `(1 - δ) * 5` plus `δ` times the normalized value of its continuation
`0, 5, 0, 5, …`. -/
theorem fiveZero_bellman {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (1 - δ) * discountedValue δ fiveZero =
      (1 - δ) * 5 + δ * ((1 - δ) * discountedValue δ zeroFive) := by
  rw [discountedValue_eq_head_add h0 h1 fiveZero_bound, fiveZero_shift]
  simp only [fiveZero, Even.zero, ↓reduceIte]
  ring

/-- The Bellman decomposition of E9.1 (a) in closed form. -/
theorem fiveZero_bellman_closed {δ : ℝ} (h0 : 0 ≤ δ) :
    (1 - δ) * 5 + δ * (5 * δ / (1 + δ)) = 5 / (1 + δ) := by
  have hb : (1 + δ) ≠ 0 := by linarith
  field_simp
  ring

/-- **E9.1 (c).** For `0 ≤ δ < 1`, the normalized value of `5, 1, 1, …` is `5 - 4 δ`. -/
theorem fiveThenOnes_value {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (1 - δ) * discountedValue δ fiveThenOnes = 5 - 4 * δ := by
  have hshift : (fun t => fiveThenOnes (t + 1)) = fun _ => (1 : ℝ) := by
    funext t
    simp [fiveThenOnes]
  have hgeo : discountedValue δ (fun _ => (1 : ℝ)) = 1 / (1 - δ) :=
    discountedGeometricSum_eq (by rw [abs_of_nonneg h0]; exact h1) 1
  rw [discountedValue_eq_head_add h0 h1 fiveThenOnes_bound, hshift, hgeo]
  have ha : (1 - δ) ≠ 0 := by linarith
  simp only [fiveThenOnes, ↓reduceIte]
  field_simp
  ring

/-- At `δ = 1/2` the three values of E9.1 are `10/3`, `5/3` and `3`. -/
theorem values_at_half :
    (1 - 1 / 2 : ℝ) * discountedValue (1 / 2) fiveZero = 10 / 3 ∧
      (1 - 1 / 2 : ℝ) * discountedValue (1 / 2) zeroFive = 5 / 3 ∧
      (1 - 1 / 2 : ℝ) * discountedValue (1 / 2) fiveThenOnes = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fiveZero_value (by norm_num) (by norm_num)]
    norm_num
  · rw [zeroFive_value (by norm_num) (by norm_num)]
    norm_num
  · rw [fiveThenOnes_value (by norm_num) (by norm_num)]
    norm_num

/-- **E9.3 (a).** At `δ = 0` the normalized value of any stream is its first payoff. -/
theorem value_at_zero (r : ℕ → ℝ) : (1 - 0) * discountedValue 0 r = r 0 := by
  unfold discountedValue
  rw [tsum_eq_single 0 fun t ht => by simp [zero_pow ht]]
  simp

/-- At `δ = 0` the three streams of E9.1 are worth `5`, `0` and `5`, the values of the closed forms
at `δ = 0`. -/
theorem values_at_zero :
    (1 - 0) * discountedValue 0 fiveZero = 5 ∧ (1 - 0) * discountedValue 0 zeroFive = 0 ∧
      (1 - 0) * discountedValue 0 fiveThenOnes = 5 := by
  simp only [value_at_zero]
  simp [fiveZero, zeroFive, fiveThenOnes]

/-- **E9.3 (b), divergence.** At `δ = 1` the discounted series of the constant stream `3, 3, …` is
not summable. -/
theorem not_summable_at_one : ¬ Summable fun t : ℕ => (1 : ℝ) ^ t * 3 := by
  intro h
  have ht := h.tendsto_atTop_zero
  simp only [one_pow, one_mul] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this

/-- **E9.3 (b), the excluded endpoint.** The normalized value of the constant stream `3, 3, …` is
`3` for every `0 ≤ δ < 1`, but at `δ = 1` the normalization factor makes the expression `0`. -/
theorem constant_value_and_endpoint :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → (1 - δ) * discountedValue δ (fun _ => (3 : ℝ)) = 3) ∧
      (1 - 1 : ℝ) * discountedValue 1 (fun _ => (3 : ℝ)) = 0 := by
  refine ⟨fun δ h0 h1 => ?_, by simp⟩
  have hgeo : discountedValue δ (fun _ => (3 : ℝ)) = 3 / (1 - δ) :=
    discountedGeometricSum_eq (by rw [abs_of_nonneg h0]; exact h1) 3
  have ha : (1 - δ) ≠ 0 := by linarith
  rw [hgeo]
  field_simp

/-! ### The prefix bound is attained -/

/-- One player with two actions. -/
abbrev Actions (_ : Unit) : Type := Bool

/-- The one-player stage game in which `true` pays `M` and `false` pays `-M`. -/
def signGame (M : ℝ) : StrategicGame Unit Actions where
  payoff _ a := if a () then M else -M
  strategy_nonempty _ := ⟨true⟩

/-- Always play `true`. -/
def always : Policy Actions := fun _ _ => true

/-- Play `true` at the first `n` dates and `false` afterwards. -/
def switchAt (n : ℕ) : Policy Actions := fun h _ => decide (h.length < n)

theorem length_historyAt (σ : Policy Actions) :
    ∀ (h : History Actions) (t : ℕ), (historyAt σ h t).length = h.length + t
  | _, 0 => rfl
  | h, t + 1 => by
    rw [historyAt, length_historyAt σ _ t, List.length_cons]
    omega

theorem signGame_bound {M : ℝ} (hM : 0 ≤ M) (a : Joint Actions) :
    |(signGame M).payoff () a| ≤ M := by
  simp only [signGame]
  split_ifs <;> simp [abs_of_nonneg hM]

/-- The realized stage payoffs of `always` and `switchAt n` from the root agree before date `n`. -/
theorem prefix_agree (M : ℝ) (n : ℕ) :
    ∀ t < n, (signGame M).payoff () (always (historyAt always [] t)) =
      (signGame M).payoff () (switchAt n (historyAt (switchAt n) [] t)) := by
  intro t ht
  simp [signGame, always, switchAt, length_historyAt, ht]

/-- **E9.4, the prefix bound from `abs_value_sub_le_of_prefix`.** -/
theorem prefix_bound {M δ : ℝ} (hM : 0 ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    |value (signGame M) δ always [] () - value (signGame M) δ (switchAt n) [] ()| ≤
      2 * M * δ ^ n :=
  abs_value_sub_le_of_prefix (signGame M) h0 h1 always (switchAt n) [] [] () (signGame_bound hM)
    n (prefix_agree M n)

/-- **E9.4, the bound is attained.** The normalized values of `always` and `switchAt n` differ by
exactly `2 M δ ^ n`. -/
theorem prefix_bound_attained {M δ : ℝ} (hM : 0 ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    value (signGame M) δ always [] () - value (signGame M) δ (switchAt n) [] () = 2 * M * δ ^ n := by
  have hr : (fun t => (signGame M).payoff () (always (historyAt always [] t))) = fun _ => M := by
    funext t
    simp [signGame, always]
  have hs : (fun t => (signGame M).payoff () (switchAt n (historyAt (switchAt n) [] t))) =
      fun t => if t < n then M else -M := by
    funext t
    simp [signGame, switchAt, length_historyAt]
  unfold value
  rw [hr, hs]
  have hb : ∀ t, |(if t < n then M else -M)| ≤ M := fun t => by
    split_ifs <;> simp [abs_of_nonneg hM]
  have hsumM := summable_discounted (r := fun _ => M) h0 h1 fun _ => (abs_of_nonneg hM).le
  have hsumS := summable_discounted h0 h1 hb
  have hsub : discountedValue δ (fun _ => M) - discountedValue δ (fun t => if t < n then M else -M)
      = ∑' t, δ ^ t * (if t < n then 0 else 2 * M) := by
    unfold discountedValue
    rw [← hsumM.tsum_sub hsumS]
    refine tsum_congr fun t => ?_
    split_ifs <;> ring
  have hsumD : Summable fun t => δ ^ t * (if t < n then (0 : ℝ) else 2 * M) :=
    (hsumM.sub hsumS).congr fun t => by split_ifs <;> ring
  have hsplit := hsumD.sum_add_tsum_nat_add n
  have hzero : ∑ t ∈ Finset.range n, δ ^ t * (if t < n then (0 : ℝ) else 2 * M) = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [Finset.mem_range.mp ht]
  have htail : ∑' t, δ ^ (t + n) * (if t + n < n then (0 : ℝ) else 2 * M) =
      δ ^ n * (2 * M / (1 - δ)) := by
    have hgeo := discountedGeometricSum_eq (by rw [abs_of_nonneg h0]; exact h1) (2 * M)
    unfold discountedGeometricSum discountedValue at hgeo
    rw [← hgeo, ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    simp only [show ¬ t + n < n by omega, ↓reduceIte, pow_add]
    ring
  rw [← mul_sub, hsub, ← hsplit, hzero, htail]
  have ha : (1 - δ) ≠ 0 := by linarith
  field_simp
  ring

end MathlibExtTest.GameTheory.DiscountedStreamExercises
