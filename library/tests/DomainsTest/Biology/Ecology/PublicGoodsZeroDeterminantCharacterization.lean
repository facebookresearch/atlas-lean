/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PublicGoodsZeroDeterminantCharacterization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.PublicGoodsZeroDeterminantCharacterization`

For three players, `c = 1` and `r = 2`:
* proportional Tit-for-Tat, a zero-determinant strategy of `main`, satisfies the conditions;
* the strategy that repeats its own last move satisfies them but is not a zero-determinant
  strategy;
* anti-Tit-for-Tat `(0, 1/2, 1)` is a zero-determinant strategy, and the reactive strategy
  `(1, 0, 0)` is not;
* ALLC lies in the convex hull of the clause on reactive strategies.
-/

open Domains.Biology.Ecology.IteratedMultiplayerDilemma
open Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
open Domains.Biology.Ecology.PublicGoodsZeroDeterminantCharacterization

example : LinearConditions 3 (fun _ j => (j : ℝ) / ((3 : ℕ) - 1)) :=
  ((publicGoods_zeroDeterminant_characterization (n := 3) (by norm_num)).1 2 1 _ 0 1 (1 / 1)
    (isZeroDeterminant_proportionalTitForTat (n := 3) (r := 2) (by norm_num) one_ne_zero 0)).1

example : ¬ ∃ l s φ, IsZeroDeterminant 3 (publicGoodsA 3 2 1) (publicGoodsB 3 2 1)
    (fun S _ => if S then 1 else 0) l s φ := by
  rw [(publicGoods_zeroDeterminant_characterization (n := 3) (by norm_num)).2.2.2.1 2 1
    one_ne_zero (by norm_num) (by norm_num) _ (fun S j _ => by cases S <;> simp)]
  intro h
  exact h.2 fun j _ => by simp

example : ∃ l s φ, IsZeroDeterminant 3 (publicGoodsA 3 2 1) (publicGoodsB 3 2 1)
    (fun _ j => if j = 0 then (1 : ℝ) else if j = 1 then 1 / 2 else 0) l s φ := by
  have h := (publicGoods_zeroDeterminant_characterization (n := 3) (by norm_num)).2.2.2.2.2.2.2.2.1
    2 1 one_ne_zero (by norm_num) (by norm_num) ![0, 1 / 2, 1]
    (fun i => by fin_cases i <;> norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  exact h.2 (by norm_num)

example : ¬ ∃ l s φ, IsZeroDeterminant 3 (publicGoodsA 3 2 1) (publicGoodsB 3 2 1)
    (fun _ j => if j = 0 then (0 : ℝ) else if j = 1 then 0 else 1) l s φ := by
  have h := (publicGoods_zeroDeterminant_characterization (n := 3) (by norm_num)).2.2.2.2.2.2.2.2.1
    2 1 one_ne_zero (by norm_num) (by norm_num) ![1, 0, 0]
    (fun i => by fin_cases i <;> norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  rw [h]
  norm_num

example : (![1, 1, 1] : Fin 3 → ℝ) ∈
    convexHull ℝ {![0, 0, 0], ![1, 1 / 2, 0], ![1, 1, 1], ![0, 1 / 2, 1]} := by
  rw [← (publicGoods_zeroDeterminant_characterization (n := 3) (by norm_num)).2.2.2.2.2.2.2.2.2.1]
  exact ⟨fun i => by fin_cases i <;> norm_num, by norm_num⟩
