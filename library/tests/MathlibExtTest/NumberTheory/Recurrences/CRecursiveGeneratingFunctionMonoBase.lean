/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CRecursiveGeneratingFunctionMonoBase
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Tests for term extraction in larger bases -/

open MetaMathlibExt

-- For the constant-one sequence at index two, the scaled values are 64/3 and 729/8.
-- Both tails are positive, but neither adds a carry.
example : Nat.floor ((2 : ℝ) ^ (2 ^ 2) * (∑' k : ℕ, (((2 : ℝ) ^ 2)⁻¹) ^ k)) % 2 ^ 2 = 1 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hf : Nat.floor ((2 : ℝ) ^ (2 ^ 2) * (1 - ((2 : ℝ) ^ 2)⁻¹)⁻¹) = 21 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hf]
  decide

example : Nat.floor ((3 : ℝ) ^ (2 ^ 2) * (∑' k : ℕ, (((3 : ℝ) ^ 2)⁻¹) ^ k)) % 3 ^ 2 = 1 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hf : Nat.floor ((3 : ℝ) ^ (2 ^ 2) * (1 - ((3 : ℝ) ^ 2)⁻¹)⁻¹) = 91 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hf]
  decide

private def spike (k : ℕ) : ℕ := if k = 2 then 3 else 0

private theorem spike_scaled (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n ^ 2) * (∑' k : ℕ, (spike k : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ k) =
      ((3 * (2 ^ n) ^ (n - 2) : ℕ) : ℝ) := by
  have hsum : (∑' k : ℕ, (spike k : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ k) =
      (3 : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
    rw [tsum_eq_single 2]
    · norm_num [spike]
    · intro k hk
      simp [spike, hk]
  have hsplit : ((2 : ℝ) ^ n) ^ n = ((2 : ℝ) ^ n) ^ (n - 2) * ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hsum, pow_two n, pow_mul, hsplit, inv_pow]
  push_cast
  field_simp

-- A client using the public theorem at the lower endpoint, with a digit one below the modulus.
example : 3 = Nat.floor ((3 : ℝ) ^ (2 ^ 2) *
    (∑' k : ℕ, (spike k : ℝ) * (((3 : ℝ) ^ 2)⁻¹) ^ k)) % 3 ^ 2 := by
  change spike 2 = _
  apply generating_function_term_representation_mono_base spike 2 2 3 (by decide) (by decide)
    (by decide) _ _ 2 (by decide)
  · intro n hn
    simp only [Nat.cast_ofNat]
    rw [spike_scaled n hn, Nat.floor_natCast]
    by_cases h : n = 2
    · subst n
      decide
    · have hd' : (2 ^ n) ^ 1 ∣ 3 * (2 ^ n) ^ (n - 2) :=
        (pow_dvd_pow (2 ^ n) (show 1 ≤ n - 2 by omega)).trans (dvd_mul_left _ _)
      have hd : 2 ^ n ∣ 3 * (2 ^ n) ^ (n - 2) := by simpa only [pow_one] using hd'
      simp [spike, h, Nat.dvd_iff_mod_eq_zero.mp hd]
  · intro n _
    apply summable_of_ne_finset_zero (s := {2})
    intro k hk
    simp [spike, Finset.notMem_singleton.mp hk]
