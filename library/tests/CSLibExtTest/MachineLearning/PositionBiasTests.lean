/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PositionBias
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tests for position bias

* With examination probabilities $1/k$ on $10$ slots and relevances in $[9/10, 1]$, every one of the
  $10! = 3628800$ orders is stable.
* For relevances $9/10$ and $1/2$ and examination weights $e_1 \ge e_2 \ge 0$, the order with the
  item of relevance $1/2$ first is stable if and only if $e_2 \le (5/9) e_1$.
* For examination probabilities $(1, 1/2)$ and relevances $(9/10, 1/2)$, the order with the item of
  relevance $1/2$ first is stable and has $19/20$ expected clicks, against $23/20$ for the other
  order; for the corrected rates it is not stable.

The first example assumes relevances in $[9/10, 1]$, and the second examination weights with
$0 \le e_2 \le e_1$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.PositionBias

open Cslib.MachineLearning.PositionBias

example (r : Fin 10 → ℝ) (hr : ∀ j, 9 / 10 ≤ r j ∧ r j ≤ 1) :
    (∀ σ : Equiv.Perm (Fin 10), Antitone fun k => 1 / ((k.val : ℝ) + 1) * r (σ k)) ∧
    Fintype.card (Equiv.Perm (Fin 10)) = 3628800 := by
  refine ⟨antitone_of_step_le (fun k => by positivity) hr fun k l hkl => ?_, ?_⟩
  · have hk : k.val ≤ 8 := by have := l.isLt; omega
    have hk' : (k.val : ℝ) ≤ 8 := by exact_mod_cast hk
    rw [hkl]
    push_cast
    rw [mul_one, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [Fintype.card_perm, Fintype.card_fin]
    decide

example {e : Fin 2 → ℝ} (he1 : 0 ≤ e 1) (he : e 1 ≤ e 0) :
    Antitone (fun k => e k * ![9 / 10, 1 / 2] (Equiv.swap 0 1 k)) ↔ e 1 ≤ 5 / 9 * e 0 := by
  rw [(two_items (r := ![9 / 10, 1 / 2]) he1 he (by norm_num) (by norm_num)).2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

example :
    Antitone (fun k => ![(1 : ℝ), 1 / 2] k * ![9 / 10, 1 / 2] (Equiv.swap 0 1 k)) ∧
    ∑ k, ![(1 : ℝ), 1 / 2] k * ![9 / 10, 1 / 2] (Equiv.swap 0 1 k) = 19 / 20 ∧
    ∑ k, ![(1 : ℝ), 1 / 2] k * ![9 / 10, 1 / 2] k = 23 / 20 ∧
    ¬ Antitone (fun k => ![(1 : ℝ), 1 / 2] k * ![9 / 10, 1 / 2] (Equiv.swap 0 1 k) /
      ![(1 : ℝ), 1 / 2] k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(two_items (e := ![(1 : ℝ), 1 / 2]) (r := ![9 / 10, 1 / 2]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · rw [(stable_div_iff (e := ![(1 : ℝ), 1 / 2]) (r := ![9 / 10, 1 / 2])
      (fun k => by fin_cases k <;> norm_num)).1]
    intro h
    have := h (show (0 : Fin 2) ≤ 1 by decide)
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    norm_num at this

end CSLibExtTest.MachineLearning.PositionBias
