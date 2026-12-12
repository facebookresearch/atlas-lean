/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases

/-!
# Comparison of the constants of the polarized matrix lemma

For every integer `g ≥ 1`, the constants
`c₁(g) = π/6 - (g/2) log(11 max(1, log g!)) / (11 max(1, log g!))` and
`c₂(g) = 3/2 + max(0, (g/2) log(2π²e/(3g)) - (1/2) log g!) / max(1, log g!)` of the proof of
Proposition 3.6 in É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux
d'isogénies*, arXiv:1105.1230v1, p. 10, satisfy `c₂(g) ≤ 11 c₁(g)`. The statement is
`GaudronRemond.polarizedMatrixLemma_constant_le`, with both constants written out.
-/

@[expose] public section

open Real
open scoped Nat

namespace GaudronRemond

-- `a/b ≤ log x` from `2.7182818286^a ≤ x^b`, since `e < 2.7182818286`.
private lemma div_le_log_of_pow {x : ℝ} (hx : 0 < x) (a b : ℕ) (hb : b ≠ 0)
    (h : (2.7182818286 : ℝ) ^ a ≤ x ^ b) : (a : ℝ) / b ≤ log x := by
  rw [le_log_iff_exp_le hx]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h1 : exp ((a : ℝ) / b) ^ b = exp 1 ^ a := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    congr 1
    field_simp
  have h2 : exp 1 ^ a ≤ (2.7182818286 : ℝ) ^ a :=
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le a
  exact (pow_le_pow_iff_left₀ (exp_pos _).le hx.le hb).1 (h1 ▸ h2.trans h)

-- `log x ≤ a/b` from `x^b ≤ 2.7182818283^a`, since `e > 2.7182818283`.
private lemma log_le_div_of_pow {x : ℝ} (hx : 0 < x) (a b : ℕ) (hb : b ≠ 0)
    (h : x ^ b ≤ (2.7182818283 : ℝ) ^ a) : log x ≤ (a : ℝ) / b := by
  rw [log_le_iff_le_exp hx]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h1 : exp ((a : ℝ) / b) ^ b = exp 1 ^ a := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    congr 1
    field_simp
  have h2 : (2.7182818283 : ℝ) ^ a ≤ exp 1 ^ a :=
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le a
  exact (pow_le_pow_iff_left₀ hx.le (exp_pos _).le hb).1 (h1 ▸ h.trans h2)

-- `2.7182818283^n ≤ e^n`.
private lemma pow_le_exp_nat (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ exp n := by
  rw [show (n : ℝ) = n * 1 by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

-- Rational bounds for `log 3`, `log 5`, `log 7`, `log 11` and `log π`.
private lemma log_three_ge : (34 / 31 : ℝ) ≤ log 3 := by
  have := div_le_log_of_pow (x := 3) (by norm_num) 34 31 (by norm_num) (by norm_num)
  norm_num at this
  exact this

private lemma log_three_le : log 3 ≤ (11 / 10 : ℝ) := by
  have := log_le_div_of_pow (x := 3) (by norm_num) 11 10 (by norm_num) (by norm_num)
  norm_num at this
  exact this

private lemma log_five_ge : (8 / 5 : ℝ) ≤ log 5 := by
  have := div_le_log_of_pow (x := 5) (by norm_num) 8 5 (by norm_num) (by norm_num)
  norm_num at this
  exact this

private lemma log_five_le : log 5 ≤ (29 / 18 : ℝ) := by
  have := log_le_div_of_pow (x := 5) (by norm_num) 29 18 (by norm_num) (by norm_num)
  norm_num at this
  exact this

private lemma log_seven_ge : (35 / 18 : ℝ) ≤ log 7 := by
  have := div_le_log_of_pow (x := 7) (by norm_num) 35 18 (by norm_num) (by norm_num)
  norm_num at this
  exact this

private lemma log_eleven_le : log 11 ≤ (12 / 5 : ℝ) := by
  have := log_le_div_of_pow (x := 11) (by norm_num) 12 5 (by norm_num) (by norm_num)
  norm_num at this
  exact this

private lemma log_pi_le : log π ≤ (63 / 55 : ℝ) := by
  have h : π ^ 55 ≤ (2.7182818283 : ℝ) ^ 63 :=
    calc π ^ 55 ≤ (3.141593 : ℝ) ^ 55 := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 55
      _ ≤ (2.7182818283 : ℝ) ^ 63 := by norm_num
  have := log_le_div_of_pow pi_pos 63 55 (by norm_num) h
  norm_num at this
  exact this

-- `log (2^a 3^b 5^c) = a log 2 + b log 3 + c log 5`.
private lemma log_two_three_five (a b c : ℕ) :
    log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c) = a * log 2 + b * log 3 + c * log 5 := by
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]

-- `log (2π²e/(3g)) = log 2 + 2 log π + 1 - log 3 - log g`.
private lemma log_two_pi_sq_e_div (g : ℕ) (hg : 1 ≤ g) :
    log (2 * π ^ 2 * exp 1 / (3 * g)) = log 2 + 2 * log π + 1 - log 3 - log g := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (exp_pos 1).ne',
    log_mul (by positivity) (by positivity), log_pow, log_exp,
    log_mul (by norm_num) hg'.ne']
  push_cast
  ring

-- The comparison from numerical data: a lower bound `mlo` for `max(1, log g!)`, an upper bound `t`
-- for `log(11 max(1, log g!))` and an upper bound `Yb ≥ 0` for the argument of `max(0, ·)`.
private lemma le_of_certificate (g : ℕ) (mlo t Yb : ℝ) (hmlo : 0 < mlo)
    (hm : mlo ≤ max 1 (log (g ! : ℝ)))
    (ht : log (11 * max 1 (log (g ! : ℝ))) ≤ t)
    (hY : (g : ℝ) / 2 * log (2 * π ^ 2 * exp 1 / (3 * g)) - 1 / 2 * log (g ! : ℝ) ≤ Yb)
    (hYb : 0 ≤ Yb) (hfin : 3 / 2 + Yb / mlo + g * t / (2 * mlo) ≤ 11 * π / 6) :
    3 / 2 + max 0 ((g : ℝ) / 2 * log (2 * π ^ 2 * exp 1 / (3 * g)) - 1 / 2 * log (g ! : ℝ)) /
        max 1 (log (g ! : ℝ)) ≤
      11 * (π / 6 - (g : ℝ) / 2 *
        (log (11 * max 1 (log (g ! : ℝ))) / (11 * max 1 (log (g ! : ℝ))))) := by
  set m := max 1 (log (g ! : ℝ)) with hm_def
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  have hX : max 0 ((g : ℝ) / 2 * log (2 * π ^ 2 * exp 1 / (3 * g)) - 1 / 2 * log (g ! : ℝ)) / m ≤
      Yb / mlo := by
    calc _ ≤ Yb / m := div_le_div_of_nonneg_right (max_le hYb hY) hm0.le
      _ ≤ Yb / mlo := div_le_div_of_nonneg_left hYb hmlo hm
  have hlog0 : 0 ≤ log (11 * m) := log_nonneg (by linarith)
  have hg0 : (0 : ℝ) ≤ g := by positivity
  have hT : g * log (11 * m) / (2 * m) ≤ g * t / (2 * mlo) := by
    calc g * log (11 * m) / (2 * m) ≤ g * t / (2 * m) := by gcongr
      _ ≤ g * t / (2 * mlo) := by
        apply div_le_div_of_nonneg_left (mul_nonneg hg0 (hlog0.trans ht)) (by positivity)
        linarith
  have heq : 11 * (π / 6 - (g : ℝ) / 2 * (log (11 * m) / (11 * m))) =
      11 * π / 6 - g * log (11 * m) / (2 * m) := by
    field_simp
  rw [heq]
  linarith

/-- **Comparison of the constants of the polarized matrix lemma.** For an integer $g \ge 1$ put

$$c_1(g) = \frac{\pi}{6} - \frac{g}{2} \cdot \frac{\log\bigl(11 \max(1, \log g!)\bigr)}{11 \max(1,
\log g!)}, \qquad c_2(g) = \frac{3}{2} + \frac{\max\bigl(0, \frac{g}{2} \log \frac{2 \pi^2 e}{3g} -
\frac{1}{2} \log g!\bigr)}{\max(1, \log g!)}.$$

Then $c_2(g) \le 11\, c_1(g)$; both constants are written out in the statement.

These are the constants of Gaudron and Rémond's proof of the matrix lemma for polarized abelian
varieties (Proposition 3.6), whose last step is this inequality. The proof checks
$g \le 6$ one by one, with rational bounds for $\log 2$, $\log 3$, $\log 5$, $\log 11$ and
$\log \pi$. For $g \ge 7$ it uses $\log g! \ge g \log g - g$ (from $g^g / g! \le e^g$),
$\log g! \le g^2$ and $\log g \ge \log 7 \ge 35/18$: then the maximum in $c_2(g)$ is $0$, as
$2 \pi^2 e^2 \le 3 g^2$, and $g \log(11 \log g!) / (2 \log g!) \le 3.6$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, the definitions of $c_1(g)$ and $c_2(g)$
and the end of the proof of Proposition 3.6, p. 10 ("on vérifie que $c_2(g) \le 11 c_1(g)$ pour
tout $g \ge 1$"). -/
theorem polarizedMatrixLemma_constant_le (g : ℕ) (hg : 1 ≤ g) :
    3 / 2 + max 0 ((g : ℝ) / 2 * log (2 * π ^ 2 * exp 1 / (3 * g)) - 1 / 2 * log (g ! : ℝ)) /
        max 1 (log (g ! : ℝ)) ≤
      11 * (π / 6 - (g : ℝ) / 2 *
        (log (11 * max 1 (log (g ! : ℝ))) / (11 * max 1 (log (g ! : ℝ))))) := by
  have l2lo := log_two_gt_d9
  have l2hi := log_two_lt_d9
  have l3lo := log_three_ge
  have l3hi := log_three_le
  have l5lo := log_five_ge
  have l5hi := log_five_le
  have l11 := log_eleven_le
  have lpi := log_pi_le
  have hpi := pi_gt_d6
  rcases Nat.lt_or_ge g 7 with h7 | h7
  · interval_cases g
    · -- `g = 1`: `log 1! = 0`.
      have hL : log ((1 : ℕ)! : ℝ) = 0 := by simp
      refine le_of_certificate 1 1 2.4 1.45 one_pos (le_max_left _ _) ?_ ?_ (by norm_num) ?_
      · rw [hL, max_eq_left zero_le_one]
        norm_num
        linarith
      · rw [log_two_pi_sq_e_div 1 le_rfl, hL]
        norm_num
        linarith
      · norm_num
        linarith
    · -- `g = 2`: `log 2! = log 2 < 1`.
      have hL : log ((2 : ℕ)! : ℝ) = log 2 := by norm_num [Nat.factorial]
      refine le_of_certificate 2 1 2.4 1.8476 one_pos (le_max_left _ _) ?_ ?_ (by norm_num) ?_
      · rw [hL, max_eq_left (by linarith)]
        norm_num
        linarith
      · rw [log_two_pi_sq_e_div 2 (by norm_num), hL]
        norm_num
        linarith
      · norm_num
        linarith
    · -- `g = 3`: `log 3! = log 2 + log 3`.
      have hL : log ((3 : ℕ)! : ℝ) = log 2 + log 3 := by
        rw [show ((3 : ℕ)! : ℝ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 0 by norm_num [Nat.factorial],
          log_two_three_five]
        norm_num
      refine le_of_certificate 3 1.78 3 1.8 (by norm_num) ?_ ?_ ?_ (by norm_num) ?_
      · rw [hL]
        exact le_max_of_le_right (by linarith)
      · rw [hL, max_eq_right (by linarith)]
        refine (log_le_iff_le_exp (by positivity)).2 ?_
        have := pow_le_exp_nat 3
        norm_num at this ⊢
        linarith
      · rw [log_two_pi_sq_e_div 3 (by norm_num), hL]
        norm_num
        linarith
      · norm_num
        linarith
    · -- `g = 4`: `log 4! = 3 log 2 + log 3` and `log 4 = 2 log 2`.
      have hL : log ((4 : ℕ)! : ℝ) = 3 * log 2 + log 3 := by
        rw [show ((4 : ℕ)! : ℝ) = 2 ^ 3 * 3 ^ 1 * 5 ^ 0 by norm_num [Nat.factorial],
          log_two_three_five]
        norm_num
      have hl4 : log ((4 : ℕ) : ℝ) = 2 * log 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 * 3 ^ 0 * 5 ^ 0 by norm_num, log_two_three_five]
        norm_num
      refine le_of_certificate 4 3.17 4 1.42 (by norm_num) ?_ ?_ ?_ (by norm_num) ?_
      · rw [hL]
        exact le_max_of_le_right (by linarith)
      · rw [hL, max_eq_right (by linarith)]
        refine (log_le_iff_le_exp (by positivity)).2 ?_
        have := pow_le_exp_nat 4
        norm_num at this ⊢
        linarith
      · rw [log_two_pi_sq_e_div 4 (by norm_num), hL, hl4]
        norm_num
        linarith
      · norm_num
        linarith
    · -- `g = 5`: `log 5! = 3 log 2 + log 3 + log 5`.
      have hL : log ((5 : ℕ)! : ℝ) = 3 * log 2 + log 3 + log 5 := by
        rw [show ((5 : ℕ)! : ℝ) = 2 ^ 3 * 3 ^ 1 * 5 ^ 1 by norm_num [Nat.factorial],
          log_two_three_five]
        norm_num
      refine le_of_certificate 5 4.77 4 0.84 (by norm_num) ?_ ?_ ?_ (by norm_num) ?_
      · rw [hL]
        exact le_max_of_le_right (by linarith)
      · rw [hL, max_eq_right (by linarith)]
        refine (log_le_iff_le_exp (by positivity)).2 ?_
        have := pow_le_exp_nat 4
        norm_num at this ⊢
        linarith
      · rw [log_two_pi_sq_e_div 5 (by norm_num), hL]
        norm_num
        linarith
      · norm_num
        linarith
    · -- `g = 6`: `log 6! = 4 log 2 + 2 log 3 + log 5` and `log 6 = log 2 + log 3`.
      have hL : log ((6 : ℕ)! : ℝ) = 4 * log 2 + 2 * log 3 + log 5 := by
        rw [show ((6 : ℕ)! : ℝ) = 2 ^ 4 * 3 ^ 2 * 5 ^ 1 by norm_num [Nat.factorial],
          log_two_three_five]
        norm_num
      have hl6 : log ((6 : ℕ) : ℝ) = log 2 + log 3 := by
        rw [show ((6 : ℕ) : ℝ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 0 by norm_num, log_two_three_five]
        norm_num
      refine le_of_certificate 6 6.56 5 0.02 (by norm_num) ?_ ?_ ?_ (by norm_num) ?_
      · rw [hL]
        exact le_max_of_le_right (by linarith)
      · rw [hL, max_eq_right (by linarith)]
        refine (log_le_iff_le_exp (by positivity)).2 ?_
        have := pow_le_exp_nat 5
        norm_num at this ⊢
        linarith
      · rw [log_two_pi_sq_e_div 6 (by norm_num), hL, hl6]
        norm_num
        linarith
      · norm_num
        linarith
  · -- `g ≥ 7`.
    set L := log (g ! : ℝ) with hL_def
    set y := log (g : ℝ) with hy_def
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
    have hg7 : (7 : ℝ) ≤ g := by exact_mod_cast h7
    have hfac0 : (0 : ℝ) < (g ! : ℝ) := by exact_mod_cast g.factorial_pos
    -- `log 7 ≤ y ≤ g - 1`.
    have hy7 : (35 / 18 : ℝ) ≤ y := log_seven_ge.trans (log_le_log (by norm_num) hg7)
    have hyg : y ≤ g - 1 := log_le_sub_one_of_pos hg0
    -- `g y - g ≤ L ≤ g y`.
    have hLlo : g * y - g ≤ L := by
      have h := log_le_log (by positivity) (pow_div_factorial_le_exp (g : ℝ) hg0.le g)
      rw [log_div (by positivity) hfac0.ne', log_pow, log_exp] at h
      linarith
    have hLhi : L ≤ g * y := by
      have h : (g ! : ℝ) ≤ (g : ℝ) ^ g := by exact_mod_cast g.factorial_le_pow
      have h' := log_le_log hfac0 h
      rwa [log_pow] at h'
    have hy1 : (0 : ℝ) ≤ y - 1 := by linarith
    have hL1 : 1 ≤ L := by nlinarith
    have hL0 : 0 < L := by linarith
    -- `log L ≤ 2 y`, from `L ≤ g²`.
    have hlogL : log L ≤ 2 * y := by
      have h : L ≤ (g : ℝ) ^ 2 := by nlinarith
      have h' := log_le_log hL0 h
      rwa [log_pow, Nat.cast_ofNat] at h'
    -- The maximum in `c₂(g)` is `0`.
    have hY : (g : ℝ) / 2 * log (2 * π ^ 2 * exp 1 / (3 * g)) - 1 / 2 * L ≤ 0 := by
      rw [log_two_pi_sq_e_div g hg]
      have h : log 2 + 2 * log π + 1 - log 3 - y ≤ y - 1 := by linarith
      nlinarith
    rw [max_eq_left hY, zero_div, add_zero, max_eq_right hL1]
    -- `g log(11 L) / (2 L) ≤ 3.6`.
    have hlog11L : log (11 * L) ≤ 12 / 5 + 2 * y := by
      rw [log_mul (by norm_num) hL0.ne']
      linarith
    have hnum : g * log (11 * L) ≤ 7.2 * L := by
      have h1 : g * log (11 * L) ≤ g * (12 / 5 + 2 * y) := mul_le_mul_of_nonneg_left hlog11L hg0.le
      have h2 : g * (12 / 5 + 2 * y) ≤ 7.2 * (g * y - g) := by nlinarith
      linarith
    have heq : 11 * (π / 6 - (g : ℝ) / 2 * (log (11 * L) / (11 * L))) =
        11 * π / 6 - g * log (11 * L) / (2 * L) := by
      field_simp
    rw [heq]
    have hfrac : g * log (11 * L) / (2 * L) ≤ 3.6 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

end GaudronRemond
