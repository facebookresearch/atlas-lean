/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.SheetEnergy
import Mathlib.Tactic

/-!
# Growth of the multiplicities and decay away from the annulus

We round up to multiples of 120. The large initial degree makes the error contributed by
each radial shell negligible, even with a coarse bound away from the thin annulus.
-/

noncomputable section
namespace AlternatingValence

open Finset

/-- The `j`th multiplicity is `120` times the ceiling of `10⁶⁰ · 1.0105ʲ`. -/
@[expose] public def degree (j : ℕ) : ℕ := 120 * ⌈(10 : ℝ) ^ 60 * (10105 / 10000) ^ j⌉₊

/-- The `j`th degree is at least `10⁶⁰ · 1.01ʲ`. -/
public lemma degree_lower (j : ℕ) :
    (10 : ℝ) ^ 60 * (101 / 100) ^ j ≤ degree j := by
  unfold degree
  push_cast
  calc
    _ ≤ (10 : ℝ) ^ 60 * (10105 / 10000) ^ j := by
      gcongr _ * ?_ ^ j
      norm_num
    _ ≤ _ := (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- The `j`th degree is at least `10⁵⁸ · (j + 1)`, by Bernoulli's inequality. -/
public lemma degree_linear (j : ℕ) : (10 : ℝ) ^ 58 * (j + 1 : ℝ) ≤ degree j := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 100 by norm_num) j
  rw [show (1 : ℝ) + 1 / 100 = 101 / 100 by norm_num] at h
  linarith [degree_lower j]

/-- All degrees are at least `10²⁰`, as required by the angular estimates. -/
public lemma degree_large (j : ℕ) : 10 ^ 20 ≤ degree j := by
  have h : (10 : ℝ) ^ 20 ≤ degree j := by linarith [degree_linear j, Nat.cast_nonneg (α := ℝ) j]
  exact_mod_cast h

/-- All degrees are positive. -/
public lemma degree_pos (j : ℕ) : 0 < degree j := by
  exact lt_of_lt_of_le (by norm_num) (degree_large j)

/-- Adjacent degrees grow by a factor between `1.01` and `1.011`. -/
public lemma degree_step (j : ℕ) :
    101 / 100 * (degree j : ℝ) ≤ degree (j + 1) ∧
    (degree (j + 1) : ℝ) ≤ 1011 / 1000 * degree j := by
  let a := (10 : ℝ) ^ 60 * (10105 / 10000) ^ j
  let b := a * (10105 / 10000)
  have ha : (10 : ℝ) ^ 60 ≤ a := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hb : 0 ≤ b := by unfold b; linarith
  have he : (10 : ℝ) ^ 60 * (10105 / 10000) ^ (j + 1) = b := by
    rw [pow_succ _ j, ← mul_assoc]
  unfold degree
  rw [he]
  push_cast
  change 101 / 100 * (120 * (⌈a⌉₊ : ℝ)) ≤ 120 * (⌈b⌉₊ : ℝ) ∧
    120 * (⌈b⌉₊ : ℝ) ≤ 1011 / 1000 * (120 * (⌈a⌉₊ : ℝ))
  have h₁ := Nat.ceil_lt_add_one (by linarith : 0 ≤ a)
  have h₂ := Nat.ceil_lt_add_one hb
  have h₃ := Nat.le_ceil a
  have h₄ := Nat.le_ceil b
  have he' : b = a * (10105 / 10000) := rfl
  constructor <;> linarith

private lemma past_degrees (i : ℕ) :
    ∑ j ∈ range (i + 1), (degree j : ℝ) ≤ 101 * degree i := by
  induction i with
  | zero => simp; linarith [Nat.cast_nonneg (α := ℝ) (degree 0)]
  | succ i ih =>
    rw [sum_range_succ]
    linarith [(degree_step i).1]

/-- The sum of degrees through index `i + 3` is at most `110` times the `i`th degree. -/
public lemma degree_sum (i : ℕ) :
    ∑ j ∈ range (i + 4), (degree j : ℝ) ≤ 110 * degree i := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ]
  linarith [past_degrees i, (degree_step i).2, (degree_step (i + 1)).2,
    (degree_step (i + 2)).2, Nat.cast_nonneg (α := ℝ) (degree i)]

private lemma inner_decay {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hu : x ≤ 1 - 1 / 10 ^ 16) :
    m * x ^ (m - 1) ≤ (10 : ℝ) ^ 16 := by
  have h : m * x ^ (m - 1) ≤ ∑ k ∈ range m, x ^ k := by
    simpa using sum_le_sum (s := range m) (f := fun _ => x ^ (m - 1)) (g := fun k => x ^ k)
      (fun i hi => pow_le_pow_of_le_one hx (by linarith) (by have := mem_range.mp hi; omega))
  have hd := geom_sum_mul x m
  have hs : 0 ≤ ∑ k ∈ range m, x ^ k := by positivity
  linarith [mul_le_mul_of_nonneg_left hu hs, pow_nonneg hx m]

private lemma outer_decay {x : ℝ} {m : ℕ} (hm : 0 < m) (hx : 1 + 1 / 10 ^ 16 ≤ x) :
    m * x ^ (m - 1) * (2 + x) ≤ (3 * 10 ^ 16 : ℝ) * (x ^ m) ^ 2 := by
  have hp : 0 < x := by linarith
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 10 ^ 16 by norm_num) m
  have h₁ : (m : ℝ) ≤ 10 ^ 16 * x ^ m := by
    linarith [h.trans (pow_le_pow_left₀ (by norm_num) hx m)]
  have h₂ := mul_le_mul_of_nonneg_left (show 2 + x ≤ 3 * x by linarith)
    (show 0 ≤ (m : ℝ) * x ^ (m - 1) by positivity)
  have he : x ^ (m - 1) * x = x ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  linarith [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.le m),
    congrArg (fun t => (m : ℝ) * t) he]

/-- Off the open annulus of half-width `10⁻¹⁶` in normalized coordinates, a positive
power has model speed at most `10¹⁸ / (1 + ‖z‖)`. -/
public lemma speed_tail {j m : ℕ} {z : ℂ} (hm : 0 < m)
    (h : ‖coord j z‖ ≤ 1 - 1 / 10 ^ 16 ∨ 1 + 1 / 10 ^ 16 ≤ ‖coord j z‖) :
    speed j m z ≤ 10 ^ 18 / (1 + ‖z‖) := by
  let x := ‖coord j z‖
  let D := ‖power j m z‖ ^ 2 + ‖power j m z - 1‖ ^ 2
  have hx : 0 ≤ x := norm_nonneg _
  have hd : 1 / 2 ≤ D := denom_bound _
  have hp : 0 < D := by linarith
  have hr := radius_pos j
  have h₁ : m * x ^ (m - 1) * (2 + x) ≤ 10 ^ 18 * D * (2 / 3) := by
    rcases h with hi | ho
    · have hl := inner_decay (m := m) hx hi
      have ht : 2 + x ≤ 3 := by change x ≤ _ at hi; linarith
      linarith [mul_le_mul hl ht (by positivity) (by positivity)]
    · have he : (x ^ m) ^ 2 ≤ D := by
        unfold D power x
        rw [norm_pow]
        exact le_add_of_nonneg_right (sq_nonneg _)
      linarith [outer_decay hm ho]
  unfold speed
  rw [(power_deriv j m z).deriv, norm_mul, norm_mul, norm_natCast, norm_pow, norm_inv, norm_arm,
    ← div_eq_mul_inv]
  change (m : ℝ) * x ^ (m - 1) / (2 / 3 * radius j) / D ≤ _
  rw [div_le_div_iff₀ hp (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hn : 1 + ‖z‖ ≤ (2 + x) * radius j := norm_bound j z
  linarith [mul_le_mul_of_nonneg_right h₁ hr.le,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ (m : ℝ) * x ^ (m - 1) by positivity)]

end AlternatingValence
