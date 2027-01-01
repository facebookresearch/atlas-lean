/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorExtrapolate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounds for the two extrapolation disks

Take natural numbers `h ≥ 1000` and `0 < n ≤ exp h` with `32 h^13 ≤ exp h`. For a
nonzero integer `b` with `|b|^(h^3) ≤ exp(h^11)`, the coefficient estimate gives the
bound `exp(5 h^11)` used for an integer array of size `h^10 × h^3`.

Let `0 < d ≤ 2 h^10`. Use any finite family of `N` nodes with `h^12 ≤ N ≤ h^14` and
`10 h^11 + 128 d h^3 ≤ N/2`. At a pair `(x,y)` require an integer `x`, `|x/n| ≤ d`,
`|y| ≤ 2`, and `|wave(x/n) - y| ≤ 8 exp(-h^18)`. If the array obeys the coefficient
bound and vanishes at such nodes with distinct abscissas, it vanishes at every pair
satisfying the same conditions for which `b y` equals an integer.
-/

open Real

namespace MetaMathlibExt.Somer

private lemma power_gap {h : ℝ} (hh : 1000 ≤ h) {i j : ℕ} (hij : i < j) :
    1000 * h ^ i ≤ h ^ j := by
  calc
    _ ≤ h * h ^ i := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = h ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hij

private lemma round_bound {h d n : ℝ} {M : ℕ} (hh : 1000 ≤ h)
    (hm : h ^ 12 ≤ M) (hm' : (M : ℝ) ≤ h ^ 14)
    (hd : 0 < d) (hn : 0 ≤ n) (he : 4 + 4 * d * n ≤ exp (3 * h)) :
    exp (h ^ 11) * (exp (M / 2 : ℝ) * (1 / 4) ^ M +
      exp (-(h ^ 18) / 2) * (4 + 4 * d * n) ^ M + exp (-(h ^ 18) / 2)) < 1 := by
  have hg := power_gap hh (show 11 < 12 by decide)
  have hg' := power_gap hh (show 15 < 18 by decide)
  have h1 := one_le_pow₀ (n := 11) (show 1 ≤ h by linarith)
  have hl := pow_le_pow_right₀ (show 1 ≤ h by linarith) (show 12 ≤ 15 by decide)
  have hml := mul_le_mul_of_nonneg_right hm' (show 0 ≤ h by linarith)
  have hq : 1 / 4 ≤ exp (-1) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_three])
  have hsum (x : ℝ) (hx : x ≤ -1) : exp x < 1 / 3 + 1 / 12 := by
    refine (exp_le_exp.mpr hx).trans_lt ?_
    rw [exp_neg, ← one_div, div_lt_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have hthird (x : ℝ) (hx : x ≤ -2) : exp x < 1 / 3 := by
    have hsmall := hsum (x / 2) (by linarith)
    rw [show x = x / 2 + x / 2 by ring, exp_add]
    nlinarith [exp_pos (x / 2)]
  rw [mul_add, mul_add]
  have ha : exp (h ^ 11) * (exp (M / 2 : ℝ) * (1 / 4) ^ M) < 1 / 3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hq M) (exp_pos _).le) (exp_pos _).le) ?_
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    apply hthird; linarith
  have hb : exp (h ^ 11) * (exp (-(h ^ 18) / 2) * (4 + 4 * d * n) ^ M) < 1 / 3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he M) (exp_pos _).le) (exp_pos _).le) ?_
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    apply hthird; linarith
  have hc : exp (h ^ 11) * exp (-(h ^ 18) / 2) < 1 / 3 := by
    rw [← exp_add]; apply hthird; linarith
  linarith

variable {h n : ℕ}

private lemma grid_size (hh : 1000 ≤ (h : ℝ)) (he : 32 * (h : ℝ) ^ 13 ≤ exp h) :
    ((h ^ 10 : ℕ) : ℝ) * (h ^ 3 : ℕ) ≤ exp h ∧
    exp (2 * h : ℝ) ^ (h ^ 10) ≤ exp (2 * (h : ℝ) ^ 11) ∧
    (2 : ℝ) ^ (h ^ 3) ≤ exp ((h : ℝ) ^ 11) := by
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    linarith [show 0 ≤ (h : ℝ) ^ 13 by positivity]
  · rw [← exp_nat_mul, Nat.cast_pow]; exact le_of_eq (congrArg exp (by ring))
  · refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) _).trans ?_
    rw [exp_one_pow, Nat.cast_pow, exp_le_exp]
    exact pow_le_pow_right₀ (by linarith) (by decide)

/-- For a natural number `h ≥ 1000` with `32 h^13 ≤ exp h` and an integer `b`
with `|b|^(h^3) ≤ exp(h^11)`, the product of `h^10 h^3`, `|b|^(h^3)`, and the
coordinate bounds `exp(2h)^(h^10) 2^(h^3)` is at most `exp(5 h^11)`. -/
public theorem coefficient_bound (hh : 1000 ≤ (h : ℝ)) (he : 32 * (h : ℝ) ^ 13 ≤ exp h)
    {b : ℤ} (hb : ‖(b : ℂ)‖ ^ (h ^ 3) ≤ exp ((h : ℝ) ^ 11)) :
    ((h ^ 10 : ℕ) : ℝ) * (h ^ 3 : ℕ) *
      (‖(b : ℂ)‖ ^ (h ^ 3) * (exp (2 * h : ℝ) ^ (h ^ 10) * 2 ^ (h ^ 3))) ≤
        exp (5 * (h : ℝ) ^ 11) := by
  obtain ⟨hc, hx, hy⟩ := grid_size hh he
  refine (mul_le_mul hc (mul_le_mul hb (mul_le_mul hx hy (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith [pow_le_pow_right₀ (show 1 ≤ (h : ℝ) by linarith) (show 1 ≤ 11 by decide)]

/-- Take natural numbers `h ≥ 1000` and `0 < n ≤ exp h` with `32 h^13 ≤ exp h`, and a
real radius `0 < d ≤ 2 h^10`. Let `N` be the size of any finite index set with
`h^12 ≤ N ≤ h^14` and `10 h^11 + 128 d h^3 ≤ N/2`. Suppose an `h^10 × h^3` integer
array with entries bounded in norm by `exp(5 h^11)` vanishes at the indexed pairs
`(x,y)` with distinct integer abscissas, `|x/n| ≤ d`, `|y| ≤ 2`, and
`|wave(x/n) - y| ≤ 8 exp(-h^18)`.

For a nonzero integer `b` with `|b|^(h^3) ≤ exp(h^11)`, it also vanishes at an
integer `u` paired with a complex `t` if `|u/n| ≤ d`, `|t| ≤ 2`,
`|wave(u/n) - t| ≤ 8 exp(-h^18)`, and `b t = c` for some integer `c`. -/
public theorem grid_step (hh : 1000 ≤ (h : ℝ)) (he : 32 * (h : ℝ) ^ 13 ≤ exp h)
    (hn : 0 < n) (hne : (n : ℝ) ≤ exp h) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2 * (h : ℝ) ^ 10)
    {ι : Type*} [Fintype ι] (hm : (h : ℝ) ^ 12 ≤ Fintype.card ι)
    (hm' : (Fintype.card ι : ℝ) ≤ (h : ℝ) ^ 14)
    (hbudget : 10 * (h : ℝ) ^ 11 + (h : ℝ) ^ 3 * (8 * (16 * d)) ≤ Fintype.card ι / (2 : ℝ))
    {a : Fin (h ^ 10) × Fin (h ^ 3) → ℤ} (ha : ∀ i, ‖(a i : ℂ)‖ ≤ exp (5 * (h : ℝ) ^ 11))
    {b : ℤ} (hb : b ≠ 0) (hb' : ‖(b : ℂ)‖ ^ (h ^ 3) ≤ exp ((h : ℝ) ^ 11))
    (x : ι → ℤ) (y : ι → ℂ) (hx : Function.Injective x)
    (hinner : ∀ i, ‖(x i : ℂ) / n‖ ≤ d) (hy : ∀ i, ‖y i‖ ≤ 2)
    (hδ : ∀ i, ‖wave ((x i : ℂ) / n) - y i‖ ≤ 8 * exp (-((h : ℝ) ^ 18)))
    (hvan : ∀ i, evaluate a (x i) (y i) = 0)
    (u : ℤ) (t : ℂ) (hu : ‖(u : ℂ) / n‖ ≤ d) (ht : ‖t‖ ≤ 2)
    (hut : ‖wave ((u : ℂ) / n) - t‖ ≤ 8 * exp (-((h : ℝ) ^ 18)))
    (hbt : ∃ c : ℤ, (b : ℂ) * t = c) : evaluate a u t = 0 := by
  obtain ⟨hc, hX, hY⟩ := grid_size hh he
  have h1 : 1 ≤ (h : ℝ) := by linarith
  have hp := pow_le_pow_right₀ h1 (show 1 ≤ 11 by decide)
  have hm1 : 16 * d ≤ exp h := by
    linarith [pow_le_pow_right₀ h1 (show 10 ≤ 13 by decide)]
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hD : (n : ℝ) * (16 * d) ≤ exp (2 * h : ℝ) := by
    rw [two_mul, exp_add]; exact mul_le_mul hne hm1 (by positivity) (by positivity)
  have hm2 : 4 + 4 * d * n ≤ exp (3 * h : ℝ) := by
    have ha' : 4 ≤ exp (2 * h : ℝ) := by linarith [add_one_le_exp (2 * h : ℝ)]
    calc
      _ ≤ 2 * exp (2 * h : ℝ) := by nlinarith
      _ ≤ exp (h : ℝ) * exp (2 * h : ℝ) := by gcongr; linarith [add_one_le_exp (h : ℝ)]
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hg : ((h ^ 10 : ℕ) : ℝ) * (h ^ 3 : ℕ) *
      (exp (2 * h : ℝ) ^ (h ^ 10) * 2 ^ (h ^ 3) * exp (5 * (h : ℝ) ^ 11)) ≤
      exp (10 * (h : ℝ) ^ 11) := by
    refine (mul_le_mul hc (mul_le_mul_of_nonneg_right (mul_le_mul hX hY
      (by positivity) (by positivity)) (exp_pos _).le) (by positivity) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]; linarith
  refine extrapolate x y hn hd hx hinner ha (one_le_exp (by positivity)) hD
    (exp_pos (-((h : ℝ) ^ 18) / 2)).le ?_ (H := exp (Fintype.card ι / 2 : ℝ)) ?_
    hy hδ hvan hb ?_ u t hu ht hut hbt
  · have hl : ((h ^ 3 : ℕ) : ℝ) ≤ exp h := by
      rw [Nat.cast_pow]; linarith [pow_le_pow_right₀ h1 (show 3 ≤ 13 by decide),
        show 0 ≤ (h : ℝ) ^ 13 by positivity]
    have h8 : 8 ≤ exp (h : ℝ) := by linarith [add_one_le_exp (h : ℝ)]
    refine (mul_le_mul (mul_le_mul hg hl (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right h8 (exp_pos _).le) (by positivity) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith [power_gap hh (show 11 < 18 by decide)]
  · refine (mul_le_mul_of_nonneg_right hg (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, Nat.cast_pow]; exact hbudget
  · exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_lt
      (round_bound hh hm hm' hd (Nat.cast_nonneg n) hm2)

end MetaMathlibExt.Somer
