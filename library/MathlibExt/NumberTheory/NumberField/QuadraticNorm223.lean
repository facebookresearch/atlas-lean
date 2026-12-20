/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed powers of eleven as norms at radicand 223

The unit $224+15\sqrt{223}$ allows descent on a putative solution of absolute norm 11.
A solution of norm $-11^3$ then suffices for all larger odd exponents, by integer scaling.

## References

* M. Baker, *Algebraic Number Theory Course Notes*, revised February 23, 2022, Chapter 3 §3,
  Exercise 11(a)–(c), p. 85, <https://sites.google.com/view/mattbakermath/publications>.
-/

namespace MathlibExt.NumberTheory

private lemma not_eleven (b : ℕ) (a : ℕ) : |(a : ℤ)^2 - 223*(b : ℤ)^2| ≠ 11 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    intro hab
    obtain ⟨hl, hu⟩ := abs_le.mp hab.le
    by_cases hb : b < 3
    · have hn : a ≤ 32 := by
        by_contra! hh
        have hpos : 0 ≤ ((a : ℤ)-32)*((a:ℤ)+32) := mul_nonneg (by omega) (by positivity)
        interval_cases b <;> norm_num at hu <;> nlinarith
      interval_cases b <;> interval_cases a <;> norm_num at hab
    · let A : ℤ := 224*a - 3345*b
      let B : ℤ := 224*b - 15*a
      have hLo : (223:ℤ)*b < 15*a := by
        by_contra! hh
        have hprod := mul_nonneg (sub_nonneg.mpr hh)
          (show (0:ℤ) ≤ 223*b + 15*a by positivity)
        nlinarith [show (3:ℤ) ≤ b by exact_mod_cast (by omega : 3 ≤ b),
          sq_nonneg ((b:ℤ)-3)]
      have hHi : 15*(a:ℤ) < 225*b := by
        by_contra! hh
        have hprod := mul_nonneg (sub_nonneg.mpr hh)
          (show (0:ℤ) ≤ 225*b + 15*a by positivity)
        nlinarith [show (3:ℤ) ≤ b by exact_mod_cast (by omega : 3 ≤ b),
          sq_nonneg ((b:ℤ)-3)]
      have hlt : B.natAbs < b := by
        have hb' : |B| < (b : ℤ) := abs_lt.mpr (by dsimp [B]; omega)
        exact_mod_cast (show (B.natAbs:ℤ) < b by simpa using hb')
      apply ih B.natAbs hlt A.natAbs
      rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
      have hid : A^2 - 223*B^2 = (a:ℤ)^2-223*(b:ℤ)^2 := by dsimp [A,B]; ring
      rw [hid]; exact hab

/-- **Powers of eleven represented by the absolute quadratic norm at 223.** The equation
$|x^2-223y^2|=11^k$ has an integral solution precisely when $k\ne1$. Solutions need not be
primitive. In particular the absolute values $11^3$ and $11^{19}$ occur, while $11$ does not.

Source: posed as an exercise in M. Baker, *Algebraic Number Theory Course Notes*, revised February
23, 2022, Chapter 3
§3, Exercise 11(a)–(c), p. 85, <https://sites.google.com/view/mattbakermath/publications>.
The all-exponents criterion and the descent proof are derived here. -/
public theorem norm_223_power_eleven_iff (k : ℕ) :
    (∃ x y : ℤ, |x ^ 2 - 223 * y ^ 2| = 11 ^ k) ↔ k ≠ 1 := by
  constructor
  · rintro ⟨x, y, h⟩ rfl; apply not_eleven y.natAbs x.natAbs
    simpa only [Int.natCast_natAbs, sq_abs, pow_one] using h
  · intro hk
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨11^m,0,?_⟩; rw [hm, pow_add]; simp [sq, abs_of_nonneg]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t+1 := ⟨m-1, by omega⟩
      refine ⟨26*11^t,3*11^t,?_⟩
      rw [show k = t+t+3 by omega, pow_add, pow_add]
      rw [show (26*(11:ℤ)^t)^2-223*(3*11^t)^2 = -(11^t*11^t*11^3) by ring]
      rw [abs_neg, abs_of_nonneg (by positivity)]

end MathlibExt.NumberTheory
