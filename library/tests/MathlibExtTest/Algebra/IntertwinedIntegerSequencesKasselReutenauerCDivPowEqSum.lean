/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntertwinedIntegerSequencesKasselReutenauerCDivPowEqSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
# Tests for `$C_n(q)/q^n$` as a solution sum

The solution set and the explicit four-term sum for `n = 3` (covering odd and even lengths
and positive, negative and zero offsets), and uniqueness corollaries for a positive and a
negative offset.
-/

@[expose] public section

namespace MathlibExtTest.Algebra.IntertwinedIntegerSequencesKasselReutenauerCDivPowEqSum

open Polynomial MetaMathlibExt

-- The four solutions for `n = 3`.
theorem test_solSet_three :
    ((Finset.Icc 1 (2 * 3) ×ˢ Finset.Icc (-((3 : ℕ) : ℤ)) (3 : ℕ)).filter
        (fun p : ℕ × ℤ => (p.1 : ℤ) * (p.1 + 1 + 2 * p.2) = 2 * ((3 : ℕ) : ℤ))) =
      ({(1, 2), (2, 0), (3, -1), (6, -3)} : Finset (ℕ × ℤ)) := by
  decide

-- The explicit four-term sum for `n = 3`.
theorem test_sum_three :
    (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (kasselReutenauerPoly 3) =
      (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) +
        ((LaurentPolynomial.T 0 + LaurentPolynomial.T 0) +
          (-(LaurentPolynomial.T (-1) + LaurentPolynomial.T 1) +
            (LaurentPolynomial.T (-3) + LaurentPolynomial.T 3)))) := by
  have hmain := (kasselReutenauer_C_div_pow_eq_sum 3 (by norm_num)).1
  rw [test_solSet_three] at hmain
  rw [hmain]
  have e1 : ((-1 : LaurentPolynomial ℤ) ^ 1) = -1 := pow_one _
  have e2 : ((-1 : LaurentPolynomial ℤ) ^ 2) = 1 := Even.neg_one_pow ⟨1, rfl⟩
  have e3 : ((-1 : LaurentPolynomial ℤ) ^ 3) = -1 := Odd.neg_one_pow ⟨1, rfl⟩
  have e6 : ((-1 : LaurentPolynomial ℤ) ^ 6) = 1 := Even.neg_one_pow ⟨3, rfl⟩
  simp only [Finset.sum_insert (show ((1, 2) : ℕ × ℤ) ∉
      ({(2, 0), (3, -1), (6, -3)} : Finset (ℕ × ℤ)) by decide),
    Finset.sum_insert (show ((2, 0) : ℕ × ℤ) ∉
      ({(3, -1), (6, -3)} : Finset (ℕ × ℤ)) by decide),
    Finset.sum_insert (show ((3, -1) : ℕ × ℤ) ∉
      ({(6, -3)} : Finset (ℕ × ℤ)) by decide),
    Finset.sum_singleton, e1, e2, e3, e6, one_mul, neg_one_mul, neg_zero, neg_neg]

-- A solution for `n = 3` with `|a| = 2` is `(1, 2)`.
theorem test_uniq_pos (h' : ℕ) (a' : ℤ) (hh' : 1 ≤ h')
    (e' : (h' : ℤ) * (h' + 1 + 2 * a') = 2 * 3) (hab : |a'| = |(2 : ℤ)|) :
    h' = 1 ∧ a' = 2 := by
  have hmain := (kasselReutenauer_C_div_pow_eq_sum 3 (by norm_num)).2
  exact hmain h' 1 a' 2 hh' (by norm_num) e' (by norm_num) hab

-- A solution for `n = 3` with `|a| = 1` is `(3, -1)`.
theorem test_uniq_neg (h' : ℕ) (a' : ℤ) (hh' : 1 ≤ h')
    (e' : (h' : ℤ) * (h' + 1 + 2 * a') = 2 * 3) (hab : |a'| = |(-1 : ℤ)|) :
    h' = 3 ∧ a' = -1 := by
  have hmain := (kasselReutenauer_C_div_pow_eq_sum 3 (by norm_num)).2
  exact hmain h' 3 a' (-1) hh' (by norm_num) e' (by norm_num) hab

end MathlibExtTest.Algebra.IntertwinedIntegerSequencesKasselReutenauerCDivPowEqSum
