/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scales for the analytic series

At stage `m ≥ 1` the desired height is `16^m`. The main exponent `4 * 16^m` cancels the
square of the exponential of that height in the area integral. Quadratic corrections in
`m` leave room on either side of the carrier frequency for convergence and radial control.
-/

open Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

/-- Half the carrier frequency at stage `m`. -/
@[expose] public def low (m : ℕ) : ℕ := 2 ^ (4 * 16 ^ m + 64 * m ^ 2)

/-- Upper bound on the degree of the boundary sum through stage `m`. -/
@[expose] public def width (m : ℕ) : ℕ := 2 ^ (8 * m + 6) * low m

/-- Budget for the sum of absolute coefficients through stage `m`. -/
@[expose] public def cost (m : ℕ) : ℝ := 2 ^ (32 * m ^ 2)

/-- Inner radius of the `m`th shell, starting with zero at `m = 0`. -/
@[expose] public def shell (m : ℕ) : ℝ := 1 - 16 / 2 ^ (4 * 16 ^ m + 48 * m ^ 2 : ℕ)

/-- Radius at which the `m`th plateau is tested. -/
@[expose] public def radius (m : ℕ) : ℝ := 1 - 1 / 2 ^ (4 * 16 ^ m + 128 * m ^ 2 : ℕ)

/-- Lower logarithmic threshold on the `m`th exit set. -/
@[expose] public def level (m : ℕ) : ℝ := 2 * log 2 * ((16 : ℝ) ^ m - 4)

/-- Half the carrier frequency is positive at each stage. -/
public theorem low_pos (m : ℕ) : 0 < low m := by unfold low; positivity

/-- The preceding degree is at most half the new carrier frequency. -/
public theorem separated (n : ℕ) : width n ≤ low (n + 1) := by
  unfold width low
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ (16 : ℕ)]
  nlinarith [Nat.zero_le (16 ^ n)]

/-- At stage `m = n + 1`, the preceding width plus the carrier frequency times
the profile degree bound `2^(8m+4)` is at most `width m`. -/
public theorem width_step (n : ℕ) :
    width n + 2 * low (n + 1) * 2 ^ (8 * (n + 1) + 4) ≤ width (n + 1) := by
  rw [show width (n + 1) = 2 ^ (8 * (n + 1) + 6) * low (n + 1) from rfl,
    show 8 * (n + 1) + 6 = 8 * (n + 1) + 4 + 2 by omega, pow_add 2 (8 * (n + 1) + 4) 2]
  have hh : 1 ≤ (2 : ℕ) ^ (8 * (n + 1) + 4) := Nat.one_le_pow _ _ (by decide)
  nlinarith [separated n, Nat.mul_le_mul_right (low (n + 1)) hh]

/-- The previous budget plus the cost of the new product fits the next budget. -/
public theorem cost_step (n : ℕ) :
    cost n + ((16 : ℝ) ^ (n + 1) + cost n) * (2 * 2 ^ (8 * (n + 1) + 4) + 1) ≤
      cost (n + 1) := by
  let x := 32 * n ^ 2 + 4 * (n + 1)
  let y := 8 * (n + 1) + 4
  have ha : cost n ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.le_add_right _ _)
  have hb : (16 : ℝ) ^ (n + 1) ≤ 2 ^ x := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  have hy : (1 : ℝ) ≤ 2 ^ y := one_le_pow₀ (by norm_num)
  have hs : x + y + 3 ≤ 32 * (n + 1) ^ 2 := by unfold x y; nlinarith
  refine le_trans ?_ (show (2 : ℝ) ^ (x + y + 3) ≤ cost (n + 1) from
    pow_le_pow_right₀ (by norm_num) hs)
  rw [pow_add (2 : ℝ) (x + y) 3, pow_add (2 : ℝ) x y]
  refine (add_le_add ha (mul_le_mul_of_nonneg_right (add_le_add hb ha) (by positivity))).trans ?_
  change 2 ^ x + (2 ^ x + 2 ^ x) * (2 * 2 ^ y + 1) ≤ _
  have hx : 0 ≤ (2 : ℝ) ^ x := by positivity
  linarith only [hx, mul_le_mul_of_nonneg_left hy hx]

/-- Each testing radius is strictly between its shell radius and one. -/
public theorem radius_bounds (m : ℕ) : 0 ≤ shell m ∧ shell m < radius m ∧ radius m < 1 := by
  unfold shell radius
  refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_), sub_lt_sub_left ?_ _,
    sub_lt_self _ (by positivity)⟩
  · rw [show (16 : ℝ) = 2 ^ 4 by norm_num]
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    have : 1 ≤ (16 : ℕ) ^ m := Nat.one_le_pow _ _ (by decide)
    omega
  · apply lt_of_le_of_lt (b := 1 / (2 : ℝ) ^ (4 * 16 ^ m + 48 * m ^ 2 : ℕ))
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    · exact div_lt_div_of_pos_right (by norm_num) (by positivity)

private theorem radius_gap (m : ℕ) : 2 * (1 - shell (m + 1)) ≤ 1 - radius m := by
  have hh : 2 * m ^ 2 + 1 ≤ (16 : ℕ) ^ m := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ 16]; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]
  unfold shell radius
  rw [sub_sub_cancel, sub_sub_cancel, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (2 : ℝ) * 16 = 2 ^ 5 by norm_num, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  rw [pow_succ (16 : ℕ)]
  nlinarith

/-- Each testing radius precedes the next shell. -/
public theorem radius_lt_shell (m : ℕ) : radius m < shell (m + 1) := by
  linarith [radius_gap m, (radius_bounds m).2.2]

/-- The shell radii increase strictly. -/
public theorem shell_strict : StrictMono shell :=
  strictMono_nat_of_lt_succ fun m => (radius_bounds m).2.1.trans (radius_lt_shell m)

/-- The shell radii tend to one. -/
public theorem shell_limit : Tendsto shell atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => 4 * 16 ^ m + 48 * m ^ 2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro m
    change m ≤ 4 * 16 ^ m + 48 * m ^ 2
    exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) m) (by omega)
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp ht
  unfold shell
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, sub_zero] using
    ((tendsto_inv_atTop_zero.comp h).const_mul 16).const_sub 1

/-- The coefficient budget times the maximal radial decay on the `m`th inner disc is
at most `2^(-m)` for `m ≥ 1`. -/
public theorem decay {m : ℕ} (hm : 1 ≤ m) : cost m * shell m ^ low m ≤ (1 / 2 : ℝ) ^ m := by
  let d := 4 * 16 ^ m + 48 * m ^ 2
  have h : shell m ≤ exp (-(16 / 2 ^ d)) := one_sub_le_exp_neg _
  have he : (low m : ℝ) * (-(16 / 2 ^ d)) = -16 * 2 ^ (16 * m ^ 2) := by
    unfold low
    push_cast
    rw [show 4 * 16 ^ m + 64 * m ^ 2 = d + 16 * m ^ 2 by unfold d; omega, pow_add]
    field_simp
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_bounds m).1 h (low m))
    (show 0 ≤ cost m by unfold cost; positivity)).trans ?_
  have hp (k : ℕ) : (2 : ℝ) ^ k = exp (k * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [← exp_nat_mul, he, cost, one_div, inv_pow, hp (32 * m ^ 2), hp m,
    ← exp_neg, ← exp_add, exp_le_exp]
  have hb : ((16 * m ^ 2 : ℕ) : ℝ) ≤ 2 ^ (16 * m ^ 2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 16 * m ^ 2)).le
  push_cast at hb ⊢
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (show 0 ≤ 32 * (m : ℝ) ^ 2 + m by positivity)
  nlinarith

/-- Multiplying the total cost and degree by the radial gap gives at most one
at every positive stage. -/
public theorem variation {m : ℕ} (hm : 1 ≤ m) : cost m * width m * (1 - radius m) ≤ 1 := by
  unfold cost width low radius
  push_cast
  rw [sub_sub_cancel, ← mul_div_assoc, mul_one, div_le_one (by positivity),
    ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- The threshold at stage `n + 1` dominates `16^n + 1`. -/
public theorem level_lower (n : ℕ) : (16 : ℝ) ^ n + 1 ≤ level (n + 1) := by
  rw [level, pow_succ]
  have hb := one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 16)
  nlinarith [log_two_gt_d9]

/-- The extra quadratic allowance in the capped log estimate pays for the reciprocal
radial gap, leaving a geometric factor. -/
public theorem exit_scale (n : ℕ) :
    exp (-2 * (100 * (n + 1 : ℝ) ^ 2 + level (n + 1))) ≤
      (1 / 2 : ℝ) ^ n * (1 - radius (n + 1)) := by
  have hp (k : ℕ) : (1 / 2 : ℝ) ^ k = exp (-(k * log 2)) := by
    rw [exp_neg, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
  have he (k : ℕ) : 1 / (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by rw [div_pow, one_pow]
  rw [radius, sub_sub_cancel, he, hp, hp, ← exp_add, exp_le_exp, level]
  push_cast
  have h := mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (show 0 ≤ (n : ℝ) + 128 * (n + 1 : ℝ) ^ 2 + 16 by positivity)
  nlinarith

/-- The ratio of successive testing radii raised to the next carrier is at most one half. -/
public theorem ratio (m : ℕ) :
    (radius m / radius (m + 1)) ^ (2 * low (m + 1)) ≤ (1 : ℝ) / 2 := by
  obtain ⟨hs, hr, _⟩ := radius_bounds (m + 1)
  have h₀ := (radius_bounds m).1.trans_lt (radius_bounds m).2.1
  have h₁ := hs.trans_lt hr
  have h : radius m / radius (m + 1) ≤ shell (m + 1) := by
    apply (div_le_iff₀ h₁).mpr
    nlinarith [radius_gap m, sq_nonneg (1 - shell (m + 1)), mul_le_mul_of_nonneg_left hr.le hs]
  have hu := (radius_bounds (m + 1)).2.1.trans (radius_bounds (m + 1)).2.2
  calc
    _ ≤ shell (m + 1) ^ (2 * low (m + 1)) := pow_le_pow_left₀ (by positivity) h _
    _ ≤ shell (m + 1) ^ low (m + 1) := pow_le_pow_of_le_one hs hu.le (by omega)
    _ ≤ cost (m + 1) * shell (m + 1) ^ low (m + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    _ ≤ _ := (decay (Nat.succ_pos m)).trans (pow_le_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_ne_zero _))

end MathlibExt.Analysis.BergmanPlateaux
