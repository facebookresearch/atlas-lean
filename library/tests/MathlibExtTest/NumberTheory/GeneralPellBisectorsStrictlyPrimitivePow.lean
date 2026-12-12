/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsStrictlyPrimitivePow
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Tests for powers of strictly primitive solutions

These examples cover positive and negative starting norms, odd and even powers, and starting
prime-power exponents greater than one. The example at the prime `2` verifies the obstruction
that requires the odd-prime hypothesis.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, Proposition 3(b).
-/

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictlyPrimitivePow

open MetaMathlibExt

example :
    let a : ℤ√2 := ⟨5, 2⟩
    IsCoprime (a ^ 2).re (2 * (a ^ 2).im) ∧ |(a ^ 2).norm| = (17 : ℤ) ^ 2 := by
  exact strictlyPrimitive_pow 2 (by norm_num)
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree 17 (by decide) (by decide)
    1 2 (by decide) (by decide) ⟨5, 2⟩
    (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by norm_num [Zsqrtd.norm_def])

example :
    let a : ℤ√2 := ⟨11, 6⟩
    IsCoprime (a ^ 3).re (2 * (a ^ 3).im) ∧ |(a ^ 3).norm| = (7 : ℤ) ^ 6 := by
  exact strictlyPrimitive_pow 2 (by norm_num)
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree 7 (by decide) (by decide)
    2 3 (by decide) (by decide) ⟨11, 6⟩
    (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by norm_num [Zsqrtd.norm_def])

example :
    let a : ℤ√2 := ⟨1, 2⟩
    IsCoprime (a ^ 3).re (2 * (a ^ 3).im) ∧ |(a ^ 3).norm| = (7 : ℤ) ^ 3 := by
  exact strictlyPrimitive_pow 2 (by norm_num)
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree 7 (by decide) (by decide)
    1 3 (by decide) (by decide) ⟨1, 2⟩
    (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by norm_num [Zsqrtd.norm_def])

example :
    let a : ℤ√2 := ⟨1, 5⟩
    IsCoprime (a ^ 2).re (2 * (a ^ 2).im) ∧ |(a ^ 2).norm| = (7 : ℤ) ^ 4 := by
  exact strictlyPrimitive_pow 2 (by norm_num)
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree 7 (by decide) (by decide)
    2 2 (by decide) (by decide) ⟨1, 5⟩
    (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by norm_num [Zsqrtd.norm_def])

example :
    let a : ℤ√3 := ⟨1, 1⟩
    IsCoprime a.re (3 * a.im) ∧ a.norm = -2 ∧
      (a ^ 2).re = 4 ∧ (a ^ 2).im = 2 ∧ ¬IsCoprime (a ^ 2).re (3 * (a ^ 2).im) := by
  norm_num [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def,
    Int.isCoprime_iff_nat_coprime]

end MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictlyPrimitivePow
