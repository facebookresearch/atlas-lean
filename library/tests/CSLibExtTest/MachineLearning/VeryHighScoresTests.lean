/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VeryHighScores
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Tests for very high scores

* One answer: it is always selected.
* Constant values: selection changes nothing.
* The example of the higher threshold: the good answer has probability `4/5` at the threshold `1`
  and `16/25` at the threshold `3`.
* Two answers of values `0` and `1` with probabilities `1/2`, for four tails, as the threshold
  grows: the tail `e^{-s^2}` for `s ≥ 0` (and `1` before) makes the good answer win; the weight
  `e^{-s}` and the logistic tail `1 / (1 + e^s)` give the probability `e / (1 + e)` to the good
  answer; the tail `(1 + s)^{-2}` for `s ≥ 0` (and `1` before) gives it back `1/2`.

The first two tests assume positivity of `G`, and `constant_values` assumes normalized weights.
-/

open Finset Filter Topology Cslib.MachineLearning.VeryHighScores

namespace CSLibExtTest.MachineLearning.VeryHighScores

/-! ### One answer and constant values -/

/-- **One answer.** The only answer is selected with probability `1`. -/
theorem one_answer (v : Fin 1 → ℝ) (G : ℝ → ℝ) (hG : ∀ s, 0 < G s) (t : ℝ) :
    selected (fun _ => 1) v G t 0 = 1 := by
  simp only [selected, Fin.sum_univ_one, one_mul]
  exact div_self (hG _).ne'

/-- **Constant values.** If every answer has the same value, the selected law is the original
one. -/
theorem constant_values {q : Fin 3 → ℝ} (hq1 : ∑ y, q y = 1) (c : ℝ) (G : ℝ → ℝ)
    (hG : ∀ s, 0 < G s) (t : ℝ) (y : Fin 3) : selected q (fun _ => c) G t y = q y := by
  simp only [selected, ← sum_mul, hq1, one_mul]
  exact mul_div_cancel_right₀ _ (hG _).ne'

/-! ### The example -/

/-- **The example at two thresholds.** The good answer has probability `4/5` given a score at least
`1`, and `16/25` given a score at least `3`. -/
theorem example_thresholds :
    selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail 1 1 = 4 / 5 ∧
      selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail 3 1 = 16 / 25 := by
  obtain ⟨-, hhigh, h1, -⟩ := higher_bar_can_hurt
  refine ⟨h1, ?_⟩
  rw [hhigh 3 (by norm_num)]
  norm_num

/-! ### Four tails -/

/-- A thin tail: `1` up to `0`, then `e^{-s^2}`. -/
noncomputable def thinTail (s : ℝ) : ℝ := Real.exp (-(max s 0) ^ 2)

/-- **A thin tail.** With the tail `e^{-s^2}` for `s ≥ 0`, the good answer wins: its probability
tends to `1`. -/
theorem thin_tail :
    Tendsto (fun t => selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] thinTail t 1) atTop
      (𝓝 1) := by
  have hratio : ∀ h, 0 < h → Tendsto (fun s => thinTail (s + h) / thinTail s) atTop (𝓝 0) := by
    intro h hh
    have hlin : Tendsto (fun s : ℝ => -(2 * h * s + h ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _
        (tendsto_id.const_mul_atTop (by positivity)))
    refine (Real.tendsto_exp_atBot.comp hlin).congr' (eventually_atTop.2 ⟨0, fun s hs => ?_⟩)
    have h1 : max (s + h) 0 = s + h := max_eq_left (by linarith)
    have h2 : max s 0 = s := max_eq_left hs
    simp only [Function.comp, thinTail, h1, h2]
    rw [← Real.exp_sub]
    ring_nf
  have h := (selected_tail_limits (q := fun _ : Fin 2 => (1 / 2 : ℝ)) (v := ![0, 1])
    (G := thinTail) (fun _ => by norm_num) (fun _ => Real.exp_pos _) (m := 1)
    (fun z => by fin_cases z <;> norm_num) ⟨1, rfl⟩).1 hratio 1
  simpa [Fin.sum_univ_two] using h

/-- **An exponential tail.** With the weight `e^{-s}`, which agrees with the exponential tail for
`s ≥ 0` and exceeds one for `s < 0`, the probability of the good answer tends to `e / (1 + e)`, the
tilt of the original law by `e^v`. -/
theorem exponential_tail :
    Tendsto (fun t => selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] (fun s => Real.exp (-s))
      t 1) atTop (𝓝 (Real.exp 1 / (1 + Real.exp 1))) := by
  have hratio : ∀ h, 0 ≤ h → Tendsto (fun s => Real.exp (-(s + h)) / Real.exp (-s)) atTop
      (𝓝 (Real.exp (-(1 * h)))) := by
    intro h _
    refine tendsto_const_nhds.congr fun s => ?_
    rw [← Real.exp_sub]
    ring_nf
  have h := (selected_tail_limits (q := fun _ : Fin 2 => (1 / 2 : ℝ)) (v := ![0, 1])
    (G := fun s => Real.exp (-s)) (fun _ => by norm_num) (fun _ => Real.exp_pos _) (m := 1)
    (fun z => by fin_cases z <;> norm_num) ⟨1, rfl⟩).2.1 1 hratio 1
  convert h using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, Real.exp_zero, mul_one]
  have := Real.exp_pos 1
  field_simp

/-- **A logistic tail.** With the tail `1 / (1 + e^s)`, the probability of the good answer tends to
`e / (1 + e)`, as for the exponential tail. -/
theorem logistic_tail :
    Tendsto (fun t => selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1]
      (fun s => 1 / (1 + Real.exp s)) t 1) atTop (𝓝 (Real.exp 1 / (1 + Real.exp 1))) := by
  have hratio : ∀ h, 0 ≤ h → Tendsto (fun s => 1 / (1 + Real.exp (s + h)) /
      (1 / (1 + Real.exp s))) atTop (𝓝 (Real.exp (-(1 * h)))) := by
    intro h _
    have he := Real.tendsto_exp_neg_atTop_nhds_zero
    have hlim : Tendsto (fun s : ℝ => (Real.exp (-s) + 1) / (Real.exp (-s) + Real.exp h)) atTop
        (𝓝 ((0 + 1) / (0 + Real.exp h))) :=
      (he.add tendsto_const_nhds).div (he.add tendsto_const_nhds) (by positivity)
    rw [zero_add, zero_add, one_div, ← Real.exp_neg] at hlim
    refine (hlim.congr fun s => ?_).trans (by rw [one_mul])
    have h1 := Real.exp_pos s
    have h2 := Real.exp_pos (-s)
    have h3 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have e : 1 / (1 + Real.exp (s + h)) / (1 / (1 + Real.exp s)) =
        (1 + Real.exp s) / (1 + Real.exp s * Real.exp h) := by
      rw [Real.exp_add]
      field_simp
    rw [e, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.exp h - 1) * h3
  have h := (selected_tail_limits (q := fun _ : Fin 2 => (1 / 2 : ℝ)) (v := ![0, 1])
    (G := fun s => 1 / (1 + Real.exp s)) (fun _ => by norm_num) (fun _ => by positivity)
    (m := 1) (fun z => by fin_cases z <;> norm_num) ⟨1, rfl⟩).2.1 1 hratio 1
  convert h using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, Real.exp_zero, mul_one]
  have := Real.exp_pos 1
  field_simp

/-- **A polynomial tail.** With the tail `(1 + s)^{-2}` for `s ≥ 0`, the probability of the bad
answer tends to `1/2`, its probability without selection. -/
theorem polynomial_tail :
    Tendsto (fun t => selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail t 0) atTop
      (𝓝 (1 / 2)) :=
  (selected_tail_limits (q := fun _ : Fin 2 => (1 / 2 : ℝ)) (v := ![0, 1]) (G := exampleTail)
    (fun _ => by norm_num) exampleTail_pos (m := 1) (fun z => by fin_cases z <;> norm_num)
    ⟨1, rfl⟩).2.2.1 (by norm_num) exampleTail_ratio 0

end CSLibExtTest.MachineLearning.VeryHighScores
