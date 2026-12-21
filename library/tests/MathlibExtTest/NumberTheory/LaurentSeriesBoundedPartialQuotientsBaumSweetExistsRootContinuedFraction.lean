/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsBaumSweetExistsRootContinuedFraction

/-!
# Tests of the Baum–Sweet root construction
-/

open MetaMathlibExt

example (n : ℕ) (P Q : Polynomial (ZMod 2))
    (h0 : P + Q ^ (2 ^ n) ≠ 0) (h1 : P + Q ^ (2 ^ n) ≠ 1) :
    ∃ f : LaurentSeries (ZMod 2),
      f ^ (2 ^ n + 1) + polyToLaurentInv Q * f ^ (2 ^ n) + polyToLaurentInv P * f +
          polyToLaurentInv Q * polyToLaurentInv P + 1 = 0 ∧
      laurentPartialQuotient f 0 = polyToLaurentInv Q ∧
      laurentPartialQuotient f 1 = polyToLaurentInv (P + Q ^ (2 ^ n)) ∧
      ∀ k, 1 ≤ k → laurentPartialQuotient f k =
        polyToLaurentInv (P ^ (2 ^ ((k - 1) * n)) + Q ^ (2 ^ (k * n))) := by
  obtain ⟨f, hf, hfirst, htail⟩ := baumSweet_exists_root_continuedFraction n P Q h0 h1
  exact ⟨f, hf, hfirst, by simpa using htail 1 (by omega), htail⟩

example : ∃ f : LaurentSeries (ZMod 2),
    f ^ 2 + laurentInvVar (ZMod 2) * f + 1 = 0 ∧
      laurentPartialQuotient f 0 = 0 ∧
      ∀ k, 1 ≤ k → laurentPartialQuotient f k = laurentInvVar (ZMod 2) := by
  have h0 : (Polynomial.X : Polynomial (ZMod 2)) + 0 ^ (2 ^ 0) ≠ 0 := by simp
  have h1 : (Polynomial.X : Polynomial (ZMod 2)) + 0 ^ (2 ^ 0) ≠ 1 := by
    simp only [pow_zero, pow_one, add_zero]
    intro h
    have hh := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
    simp [Polynomial.coeff_one] at hh
  obtain ⟨f, hf, hfirst, htail⟩ := baumSweet_exists_root_continuedFraction 0
    Polynomial.X 0 h0 h1
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa [polyToLaurentInv_zero, polyToLaurentInv_X] using hf
  · simpa [polyToLaurentInv_zero] using hfirst
  · intro k hk
    simpa [polyToLaurentInv_X] using htail k hk

example : ∃ f : LaurentSeries (ZMod 2),
    f ^ 3 + polyToLaurentInv Polynomial.X * f ^ 2 + polyToLaurentInv Polynomial.X * f +
        polyToLaurentInv Polynomial.X * polyToLaurentInv Polynomial.X + 1 = 0 ∧
      laurentPartialQuotient f 0 = polyToLaurentInv Polynomial.X ∧
      ∀ k, 1 ≤ k → laurentPartialQuotient f k =
        polyToLaurentInv (Polynomial.X ^ (2 ^ (k - 1)) + Polynomial.X ^ (2 ^ k)) := by
  have h0 : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X ^ (2 ^ 1) ≠ 0 := by
    intro h
    have hh := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
    norm_num [Polynomial.coeff_X_pow] at hh
  have h1 : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X ^ (2 ^ 1) ≠ 1 := by
    intro h
    have hh := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hh
  obtain ⟨f, hf, hfirst, htail⟩ := baumSweet_exists_root_continuedFraction 1
    Polynomial.X Polynomial.X h0 h1
  exact ⟨f, by simpa using hf, hfirst, by simpa using htail⟩
