/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parameters for the grid construction

Taking `t` to be a square lets the elementary bound `log u ≤ u` at `u = √t`
control the logarithmic error in the distance estimate.
-/

open Real

namespace MathlibExt.GraphTheory.AntipodalGrid

@[expose] public noncomputable section

private theorem distance_scale (u : ℕ) (hu : 1000000 ≤ u) {d t : ℕ} (ht : t = u ^ 2)
    (hd : d = 4 * t ^ 4) :
    4 * (3 * (d : ℝ) + 72 * (16 * d : ℝ) ^ 2 * log d) ≤ (d : ℝ) ^ 2 * t := by
  have hp : 0 < u := by omega
  have hu' : (1000000 : ℝ) ≤ u := by exact_mod_cast hu
  have hd' : 1 ≤ (d : ℝ) := by
    have : 0 < d := by rw [hd, ht]; positivity
    exact_mod_cast this
  have hlog : log (d : ℝ) ≤ 4 + 8 * u := by
    rw [hd, ht]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < u)]
  have ht' : 12 + 73728 * log (d : ℝ) ≤ t := by
    rw [ht, Nat.cast_pow]
    nlinarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg u)]
  linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg (d : ℝ)),
    mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg d)]

/-- For every `c > 0` and natural cutoff `N`, one can choose `t ≥ 3` and `d = 4t⁴ > 64`
such that `(16d)^d ≥ N`, `3 ≤ 8ct`, and the distance estimate
`4(3d + 72(16d)² log d) ≤ d²t` holds. -/
theorem grid_parameters {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ t d : ℕ, 3 ≤ t ∧ d = 4 * t ^ 4 ∧ 64 < d ∧ N ≤ (16 * d) ^ d ∧ 3 ≤ 8 * c * t ∧
      4 * (3 * (d : ℝ) + 72 * (16 * d : ℝ) ^ 2 * log d) ≤ (d : ℝ) ^ 2 * t := by
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / (8 * c))
  let u := 1000000 + N + m
  let t := u ^ 2
  let d := 4 * t ^ 4
  have hu : 1000000 ≤ u := by unfold u; omega
  have ht : u ≤ t := Nat.le_self_pow (by decide) _
  have htd : t ≤ t ^ 4 := Nat.le_self_pow (by decide) _
  have hd : 64 < d := by unfold d; omega
  refine ⟨t, d, by omega, rfl, hd, ?_, ?_, distance_scale u hu rfl rfl⟩
  · have : N ≤ u := by unfold u; omega
    exact le_trans (show N ≤ 16 * d by unfold d; omega) (Nat.le_self_pow (by omega) _)
  · rw [mul_comm, ← div_le_iff₀ (by positivity)]
    have : m ≤ t := (show m ≤ u by unfold u; omega).trans ht
    exact hm.le.trans (Nat.cast_le.mpr this)

/-- If `d > 64` and `(16d)^d ≤ n ≤ 2(16d)^d`, any natural `a` with
`a d³ < 2(16d)^d` is strictly smaller than `n / log n`. -/
theorem below_log {d n a : ℕ} (hd : 64 < d) (hn : (16 * d) ^ d ≤ n)
    (hn' : n ≤ 2 * (16 * d) ^ d) (ha : a * d ^ 3 < 2 * (16 * d) ^ d) :
    (a : ℝ) < (n : ℝ) / log n := by
  have hd' : 64 < (d : ℝ) := by exact_mod_cast hd
  have hp : 1 < n := lt_of_lt_of_le (by omega : 1 < 16 * d)
    ((Nat.le_self_pow (by omega) _).trans hn)
  have hlog : log (n : ℝ) ≤ 32 * (d : ℝ) ^ 2 := by
    have hle : (n : ℝ) ≤ 2 * (16 * (d : ℝ)) ^ d := by exact_mod_cast hn'
    apply (Real.log_le_log (by positivity) hle).trans
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h₁ := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 16 * d)
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d)]
  have hbound : (a : ℝ) * d ^ 3 < 2 * (n : ℝ) := by
    exact_mod_cast (ha.trans_le (Nat.mul_le_mul_left 2 hn))
  rw [lt_div_iff₀ (Real.log_pos (by exact_mod_cast hp))]
  have h : 2 * log (n : ℝ) ≤ (d : ℝ) ^ 3 := by
    linarith [mul_lt_mul_of_pos_right hd' (by positivity : 0 < (d : ℝ) ^ 2)]
  linarith only [hbound, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a)]

end

end MathlibExt.GraphTheory.AntipodalGrid
