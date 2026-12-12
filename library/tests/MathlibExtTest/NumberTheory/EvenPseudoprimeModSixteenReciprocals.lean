/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeModSixteenReciprocals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset MathlibExt.NumberTheory.EvenPseudoprimeModSixteenReciprocals

private theorem orderOf_two_seven : orderOf (2 : ZMod 7) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

open scoped Classical in
private noncomputable def window (k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊Real.exp (k + 1)⌋₊).filter fun N : ℕ =>
    Real.exp k < N ∧ N ≡ 7 [MOD 7 * orderOf (2 : ZMod 7)] ∧ (N % 16 = 2 ∨ N % 16 = 14)

private theorem window_eq_nat_filter (k : ℕ) :
    window k = (Icc (⌊Real.exp k⌋₊ + 1) ⌊Real.exp (k + 1)⌋₊).filter
      (fun N : ℕ => N ≡ 7 [MOD 21] ∧ (N % 16 = 2 ∨ N % 16 = 14)) := by
  classical
  ext N
  simp only [window, mem_filter, mem_Icc, orderOf_two_seven,
    ← Nat.floor_lt (Real.exp_nonneg (k : ℝ))]
  constructor
  · rintro ⟨⟨_, hub⟩, hlo, h⟩
    exact ⟨⟨hlo, hub⟩, h⟩
  · rintro ⟨⟨hlo, hub⟩, h⟩
    exact ⟨⟨by omega, hub⟩, hlo, h⟩

private theorem exp_nat (n : ℕ) : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
  simpa only [mul_one] using Real.exp_nat_mul 1 n

private theorem floor_exp_six : ⌊Real.exp 6⌋₊ = 403 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 6), exp_nat, Nat.floor_eq_iff (by positivity)]
  constructor
  · calc
      (403 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 := by norm_num
      _ ≤ _ := by gcongr; exact Real.exp_one_gt_d9.le
  · calc
      Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 := by gcongr; exact Real.exp_one_lt_d9.le
      _ < _ := by norm_num

private theorem floor_exp_seven : ⌊Real.exp 7⌋₊ = 1096 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 7), exp_nat, Nat.floor_eq_iff (by positivity)]
  constructor
  · calc
      (1096 : ℝ) ≤ (2.7182818283 : ℝ) ^ 7 := by norm_num
      _ ≤ _ := by gcongr; exact Real.exp_one_gt_d9.le
  · calc
      Real.exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 := by gcongr; exact Real.exp_one_lt_d9.le
      _ < _ := by norm_num

-- At k = 0 the only integer in the exponential window is 2, which fails the mod-21 test.
example : window 0 = ∅ := by
  have hfloor : ⌊Real.exp 1⌋₊ = 2 :=
    (Nat.floor_eq_iff (Real.exp_nonneg _)).2 ⟨by exact_mod_cast Real.exp_one_gt_two.le,
      by convert Real.exp_one_lt_three using 1; norm_num⟩
  rw [window_eq_nat_filter]
  norm_num [Real.exp_zero, hfloor]
  decide

-- At k = 6 both residues occur twice, once in each successive interval of length 336.
private theorem window_six : window 6 = {574, 658, 910, 994} := by
  rw [window_eq_nat_filter]
  norm_num only [Nat.cast_ofNat, show (6 : ℝ) + 1 = 7 by norm_num, floor_exp_six, floor_exp_seven]
  decide +kernel

example : (336 : ℝ) ≤ Real.exp 6 ∧ ∑ N ∈ window 6, (1 : ℝ) / N ≤ 1 / (4 * 7 * 3) := by
  refine ⟨?_, ?_⟩
  · exact le_trans (by norm_num : (336 : ℝ) ≤ 403)
      ((Nat.floor_eq_iff (Real.exp_nonneg _)).mp floor_exp_six).1
  · rw [window_six]
    norm_num [Finset.sum_insert]

example : ∑ N ∈ window 6, (1 : ℝ) / N ≤
    (1 / 8 + 4 * Real.exp (-6) * 7 * 3) / (7 * 3) := by
  calc
    _ ≤ (1 : ℝ) / (8 * 7 * 3) := by
      rw [window_six]
      norm_num [Finset.sum_insert]
    _ = (1 / 8 : ℝ) / (7 * 3) := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by norm_num)

example : (16 * 7 * 3 ≤ Real.exp 6 → ∑ N ∈ window 6, (1 : ℝ) / N ≤ 1 / (4 * 7 * 3)) ∧
    ∑ N ∈ window 6, (1 : ℝ) / N ≤ (1 / 8 + 4 * Real.exp (-6) * 7 * 3) / (7 * 3) := by
  have hp : Nat.Prime 7 := by decide
  have hpodd : Odd (7 : ℕ) := by decide
  have hl : Odd (orderOf (2 : ZMod 7)) := by rw [orderOf_two_seven]; decide
  have h := sum_inv_modEq_orderOf_mod_sixteen_le hp hpodd hl 6
  dsimp only at h
  simpa [window, orderOf_two_seven] using h
