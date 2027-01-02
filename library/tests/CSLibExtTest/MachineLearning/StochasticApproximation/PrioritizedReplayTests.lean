/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.PrioritizedReplay
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for prioritized replay without importance correction

* A buffer of $100$ rewards with one reward $1$ and $99$ rewards $0$, exponents $\alpha = 1$ and
  $\beta = 0$: the expected update vanishes exactly at $1/(1 + \sqrt{99})$, which lies between
  $9/100$ and $1/10$, while the mean is $1/100$.
* The buffer $(0, 0, 3)$ with $\alpha = 1$ and $\beta = 0$: the expected update vanishes exactly at
  $3/(1 + \sqrt 2) = 3(\sqrt 2 - 1)$.
* The same buffer with $\alpha = 0$: the expected update vanishes exactly at the mean $1$.

Every hypothesis of the examples is proved.
-/

open Finset Cslib.MachineLearning.StochasticApproximation.PrioritizedReplay

-- One reward `1` among `100` rewards.
private noncomputable def rare : Fin 100 → ℝ := fun t => if t = 0 then 1 else 0

private lemma card_rare : #{t | rare t = 1} = 1 := by
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext t
  by_cases h : t = 0 <;> simp [rare, h]

example : ∀ Q, expectedReplayUpdate 1 0 rare Q = 0 ↔ Q = 1 / (1 + √99) := by
  intro Q
  have h := (replay_two_values (α := 1) (β := 0) (by norm_num) (by norm_num) zero_lt_one
    (fun t => by by_cases hi : t = 0 <;> simp [rare, hi]) card_rare one_pos
    (by simp)).1 Q
  rw [h, Real.sqrt_eq_rpow]
  norm_num

example : 9 / 100 < 1 / (1 + √99) ∧ 1 / (1 + √99) < 1 / 10 := by
  have h1 : (9 : ℝ) < √99 := by
    rw [show (9 : ℝ) = √81 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : √99 < 10 := by
    rw [show (10 : ℝ) = √100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

-- The buffer `(0, 0, 3)`.
private noncomputable def small : Fin 3 → ℝ := ![0, 0, 3]

private lemma card_small : #{t | small t = 3} = 1 := by
  rw [card_eq_one]
  refine ⟨2, ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  fin_cases t <;> norm_num [small]

example : ∀ Q, expectedReplayUpdate 1 0 small Q = 0 ↔ Q = 3 * (√2 - 1) := by
  intro Q
  have h := (replay_two_values (α := 1) (β := 0) (by norm_num) (by norm_num)
    (show (0 : ℝ) < 3 by norm_num) (fun t => by fin_cases t <;> simp [small]) card_small one_pos
    (by simp)).1 Q
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < 1 + √2 := by positivity
  rw [h, Real.sqrt_eq_rpow]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  constructor <;> intro hQ <;> rw [hQ] <;> field_simp <;> nlinarith

example : ∀ Q, expectedReplayUpdate 0 0 small Q = 0 ↔ Q = 1 := by
  intro Q
  have h := (replay_fixed_point (α := 0) (β := 0) (y := small) le_rfl (by norm_num)
    ⟨0, 2, by norm_num [small]⟩).2.2.2.2 (by norm_num) Q
  rw [h]
  simp [small, Fin.sum_univ_three]
