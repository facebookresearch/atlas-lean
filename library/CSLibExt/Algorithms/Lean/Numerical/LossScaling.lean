/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.IEEESemantics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Loss scaling by a power of two is IEEE rounding with a lower underflow exponent

Rounding to nearest, ties to even, with gradual underflow at precision $p \ge 1$ and smallest
last-place exponent $q$ gives $0$ exactly for $|x| \le 2^{q-1}$: in binary16, where $p = 11$ and
$q = -24$, every number of absolute value at most $2^{-25}$ becomes $0$. Multiplying by $2^k$ before
rounding and dividing by $2^k$ after it, as loss scaling does for the gradients of a network trained
in low precision, is exactly rounding with the smallest exponent $q - k$, in each of the four
rounding modes that IEEE 754 requires for binary formats, with gradual underflow and no largest
exponent. The rounding is the one of `RoundingMode.round`: its exponent has no upper bound, so it
never overflows, and the largest finite number of a format enters only through the tests.

* `round_nearestEven_eq_zero_iff`: for $p \ge 1$ and every integer $q$, rounding to nearest, ties to
  even, with gradual underflow gives $0$ exactly when $|x| \le 2^{q-1}$.
* `round_two_zpow_mul`: in each of the four rounding modes that IEEE 754 requires for binary
  formats, with gradual underflow and no largest exponent, for every natural number $p$ and integers
  $q$ and $k$, rounding $2^k x$ with the smallest exponent $q$ gives $2^k$ times the rounding of $x$
  with the smallest exponent $q - k$.

**Reading.** In binary16 with the loss scale $2^{16}$, a gradient entry becomes $0$ exactly when its
absolute value is at most $2^{-41}$ instead of $2^{-25}$ (test). The scaled entry stays at most the
largest finite number of binary16, $65504$, in absolute value exactly when the entry is at most
$65504/65536$ in absolute value (test); the rounding itself does not overflow.

## References

Related, in substance: loss scaling in P. Micikevicius et al., *Mixed precision training*, ICLR
2018.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.FloatingPoint.LossScaling

open Cslib.Algorithms.Lean.FloatingPoint Cslib.Algorithms.Lean.FloatingPoint.IEEE

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

-- the integer logarithm of `2 ^ k * y` for `y > 0`
private lemma log_two_zpow_mul {y : K} (hy : 0 < y) (k : ℤ) :
    Int.log 2 ((2 : K) ^ k * y) = Int.log 2 y + k := by
  have h1 : (2 : K) ^ Int.log 2 y ≤ y := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hy
  have h2 : y < (2 : K) ^ (Int.log 2 y + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) y
  have hk := two_zpow_pos (K := K) k
  have hpos : 0 < (2 : K) ^ k * y := mul_pos hk hy
  have hlo : (2 : K) ^ (Int.log 2 y + k) ≤ 2 ^ k * y := by
    rw [zpow_add₀ two_ne_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 hk.le
  have hhi : (2 : K) ^ k * y < 2 ^ (Int.log 2 y + k + 1) := by
    rw [show Int.log 2 y + k + 1 = (Int.log 2 y + 1) + k by ring, zpow_add₀ two_ne_zero, mul_comm]
    exact mul_lt_mul_of_pos_right h2 hk
  have h3 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hpos).1 (by simpa using hlo)
  have h4 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hpos).1 (by simpa using hhi)
  omega

/-- **For $p \ge 1$, rounding to nearest, ties to even, with gradual underflow at the smallest
last-place exponent $q$ gives $0$ exactly when $|x| \le 2^{q-1}$.** Let $K$ be a linearly ordered
field with a floor function, $p \ge 1$ a natural number, $q$ an integer and $x \in K$. Then the
rounding of $x$ to nearest, ties to even, at precision $p$ with the smallest last-place exponent $q$
is $0$ if and only if $|x| \le 2^{q-1}$. At $|x| = 2^{q-1}$ the scaled value $\pm 1/2$ rounds to the
even integer $0$.

Source: derived here. -/
theorem round_nearestEven_eq_zero_iff {p : ℕ} (hp : 1 ≤ p) (qmin : ℤ) (x : K) :
    RoundingMode.nearestEven.round p qmin x = 0 ↔ |x| ≤ 2 ^ (qmin - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [RoundingMode.round_zero, abs_zero, true_iff]
    exact (two_zpow_pos _).le
  have hax : 0 < |x| := abs_pos.2 hx
  have hlog : (2 : K) ^ Int.log 2 |x| ≤ |x| := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hax
  set e := max (ulpExp p x) qmin with he
  have he0 := two_zpow_pos (K := K) e
  have hround : RoundingMode.nearestEven.round p qmin x = (rne (x / 2 ^ e) : K) * 2 ^ e := rfl
  rw [hround, mul_eq_zero, Int.cast_eq_zero, or_iff_left he0.ne']
  constructor
  · intro h0
    have hhalf : |x / 2 ^ e| ≤ 1 / 2 := by
      have := abs_rne_sub_le_half (x / 2 ^ e)
      rwa [h0, Int.cast_zero, zero_sub, abs_neg] at this
    rw [abs_div, abs_of_pos he0, div_le_iff₀ he0] at hhalf
    have hle : |x| ≤ 2 ^ (e - 1) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]
      linarith
    -- the exponent is `qmin`: a larger one would make `|x| ≥ 2 ^ e`
    have hq : e = qmin := by
      by_contra hne
      have hue : e = ulpExp p x := by rw [he]; omega
      have hge : (2 : K) ^ e ≤ |x| := by
        refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) hlog
        rw [hue, ulpExp]
        omega
      have : (2 : K) ^ (e - 1) < 2 ^ e := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith
    rwa [hq] at hle
  · intro hle
    -- the exponent is `qmin`
    have hlq : Int.log 2 |x| ≤ qmin - 1 := by
      by_contra hc
      have : (2 : K) ^ (qmin - 1) < 2 ^ Int.log 2 |x| :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith
    have hq : e = qmin := by
      rw [he, ulpExp]
      omega
    rw [hq]
    set m := x / 2 ^ qmin with hm
    have hm2 : |m| ≤ 1 / 2 := by
      have h2q := two_zpow_pos (K := K) qmin
      rw [hm, abs_div, abs_of_pos h2q, div_le_iff₀ h2q]
      rw [zpow_sub₀ two_ne_zero, zpow_one] at hle
      linarith
    have hclose := abs_rne_sub_le m 0
    rw [Int.cast_zero, zero_sub, abs_neg] at hclose
    have hr1 : |(rne m : K)| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (rne m : K) m
      linarith
    have hr1' : |rne m| ≤ 1 := by exact_mod_cast hr1
    rcases abs_le.1 hr1' with ⟨hlo, hhi⟩
    have hcase : rne m = -1 ∨ rne m = 0 ∨ rne m = 1 := by omega
    have hm2' := abs_le.1 hm2
    rcases hcase with h | h | h
    · -- `rne m = -1` forces `m = -1/2`, a tie, and `-1` is odd
      rw [h] at hclose
      push_cast at hclose
      have h1 : -(-1 - m) ≤ |m| := (neg_le_abs _).trans hclose
      have hm' : m = -1 / 2 := by linarith [hm2'.1, hm2'.2]
      have hev := even_rne_of_abs_sub_eq_half (m := m) (by rw [h, hm']; norm_num)
      rw [h] at hev
      exact absurd hev (by decide)
    · exact h
    · -- `rne m = 1` forces `m = 1/2`, a tie, and `1` is odd
      rw [h] at hclose
      push_cast at hclose
      have h1 : 1 - m ≤ |m| := (le_abs_self _).trans hclose
      have hm' : m = 1 / 2 := by linarith [hm2'.1, hm2'.2]
      have hev := even_rne_of_abs_sub_eq_half (m := m) (by rw [h, hm']; norm_num)
      rw [h] at hev
      exact absurd hev (by decide)

/-- **In each of the four rounding modes that IEEE 754 requires for binary formats, with gradual
underflow and no largest exponent, for every integer $k$, rounding $2^k x$ with the smallest
last-place exponent $q$ gives $2^k$ times the rounding of $x$ with the smallest exponent $q - k$.**
Let $K$ be a linearly ordered field with a
floor function, $r$ one of the 4 rounding modes, $p$ a natural number, $q$ and $k$ integers and
$x \in K$. Then the rounding of $2^k x$ in mode $r$ at precision $p$ with the smallest last-place
exponent $q$ equals $2^k$ times the rounding of $x$ in mode $r$ at precision $p$ with the smallest
last-place exponent $q - k$.

Source: derived here. -/
theorem round_two_zpow_mul (r : RoundingMode) (p : ℕ) (qmin k : ℤ) (x : K) :
    r.round p qmin (2 ^ k * x) = 2 ^ k * r.round p (qmin - k) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero, RoundingMode.round_zero]
  have hk := two_zpow_pos (K := K) k
  have hulp : ulpExp p ((2 : K) ^ k * x) = ulpExp p x + k := by
    rw [ulpExp, ulpExp, abs_mul, abs_of_pos hk, log_two_zpow_mul (abs_pos.2 hx)]
    ring
  have hmax : max (ulpExp p x + k) qmin = max (ulpExp p x) (qmin - k) + k := by
    rw [← max_add_add_right, sub_add_cancel]
  simp only [RoundingMode.round, hulp, hmax]
  rw [zpow_add₀ two_ne_zero, show (2 : K) ^ k * x / (2 ^ max (ulpExp p x) (qmin - k) * 2 ^ k) =
    x / 2 ^ max (ulpExp p x) (qmin - k) by field_simp]
  ring

end Cslib.Algorithms.Lean.FloatingPoint.LossScaling
