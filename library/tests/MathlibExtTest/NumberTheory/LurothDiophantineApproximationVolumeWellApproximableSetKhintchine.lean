/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothDiophantineApproximationVolumeWellApproximableSetKhintchine
import Mathlib.Analysis.PSeries

/-! # Tests for Khintchine's theorem -/

open MetaMathlibExt MeasureTheory

example : volume (wellApproximableSet (fun n ↦ (1 / 2 : ℝ) ^ (n + 1))) = 0 := by
  let ψ (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hψ0 (n : ℕ) : 0 ≤ ψ n := by dsimp [ψ]; positivity
  have hψ : Antitone ψ := by
    apply antitone_nat_of_succ_le
    intro n
    change (1 / 2 : ℝ) ^ (n + 1 + 1) ≤ (1 / 2 : ℝ) ^ (n + 1)
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have hψ1 (n : ℕ) : ψ n ≤ 1 / 2 := (hψ (Nat.zero_le n)).trans_eq (pow_one _)
  apply (volume_wellApproximableSet_khintchine ψ hψ0 hψ1 hψ).1
  simpa only [ψ, pow_succ] using
    (summable_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_right
      (1 / 2 : ℝ)

example :
    volume (wellApproximableSet (fun n ↦ (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)))) = 1 := by
  let ψ (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))
  have hψ0 (n : ℕ) : 0 ≤ ψ n := by dsimp [ψ]; positivity
  have hψ : Antitone ψ := by
    intro m n hmn
    dsimp [ψ]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hψ1 (n : ℕ) : ψ n ≤ 1 / 2 := (hψ (Nat.zero_le n)).trans_eq (by norm_num [ψ])
  apply (volume_wellApproximableSet_khintchine ψ hψ0 hψ1 hψ).2
  intro hsum
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  convert hsum.mul_left (2 : ℝ) using 1
  ext n
  dsimp [ψ]
  ring
