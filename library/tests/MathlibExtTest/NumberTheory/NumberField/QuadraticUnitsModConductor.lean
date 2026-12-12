/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Tests for the number of units of `𝒪_K / f𝒪_K` for a quadratic field
-/

set_option autoImplicit false

@[expose] public section

namespace QuadraticUnitsModConductorTest

open UniqueFactorizationMonoid

/-- The Gaussian field `ℚ(i) = ℚ(ζ₄)` has degree `2`. -/
theorem finrank_cyclotomicField_four : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have h := @IsCyclotomicExtension.finrank 4 _ ℚ (CyclotomicField 4 ℚ) _ _ _ _
    (CyclotomicField.isCyclotomicExtension 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (n := 4) (by norm_num))
  rw [show Nat.totient 4 = 2 by decide] at h
  convert h

/-- The count for `ℚ(i)` and `f = 6`. -/
example :
    (Nat.card ((integralClosure ℤ (CyclotomicField 4 ℚ)) ⧸
        Ideal.span {((6 : ℕ) : integralClosure ℤ (CyclotomicField 4 ℚ))})ˣ : ℚ) =
      ((6 : ℕ) : ℚ) ^ 2 * ∏ p ∈ (6 : ℕ).primeFactors,
        ((1 - 1 / (p : ℚ)) *
          (1 - (NumberField.quadraticSplittingSign (CyclotomicField 4 ℚ) p : ℚ) / p)) :=
  NumberField.natCard_units_quotient_span_natCast finrank_cyclotomicField_four 6 (by norm_num)

/-- The decomposition of `3` in `ℚ(i)` has one of the three shapes. (The statement is left to be
inferred: written out with `integralClosure ℤ (CyclotomicField 4 ℚ)`, the elaborator picks
Mathlib's `ℤ`-algebra structure on `CyclotomicField`, and instance search then does not see the
Dedekind domain instance stated for `algebraInt`.) -/
example := NumberField.normalizedFactors_span_natCast_of_finrank_eq_two
  finrank_cyclotomicField_four Nat.prime_three

/-- The splitting sign of `5` in `ℚ(i)` detects whether `5𝒪` is prime. -/
example := NumberField.quadraticSplittingSign_eq_neg_one_iff finrank_cyclotomicField_four
  Nat.prime_five

variable {K : Type*} [Field K] [NumberField K]

/-- For an inert prime `p`, `#(𝒪_K/p𝒪_K)ˣ = p² - 1`. -/
example (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hχ : NumberField.quadraticSplittingSign K p = -1) :
    (Nat.card ((integralClosure ℤ K) ⧸ Ideal.span {(p : integralClosure ℤ K)})ˣ : ℚ) =
      (p : ℚ) ^ 2 - 1 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [NumberField.natCard_units_quotient_span_natCast hK p hp.pos, hp.primeFactors,
    Finset.prod_singleton, hχ]
  field_simp
  ring

/-- For a split prime `p`, `#(𝒪_K/p𝒪_K)ˣ = (p - 1)²`. -/
example (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hχ : NumberField.quadraticSplittingSign K p = 1) :
    (Nat.card ((integralClosure ℤ K) ⧸ Ideal.span {(p : integralClosure ℤ K)})ˣ : ℚ) =
      ((p : ℚ) - 1) ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [NumberField.natCard_units_quotient_span_natCast hK p hp.pos, hp.primeFactors,
    Finset.prod_singleton, hχ]
  field_simp
  ring

/-- The sign is `1`, `-1` or `0`. -/
example (p : ℕ) :
    NumberField.quadraticSplittingSign K p = 1 ∨ NumberField.quadraticSplittingSign K p = -1 ∨
      NumberField.quadraticSplittingSign K p = 0 :=
  NumberField.quadraticSplittingSign_eq_one_or K p

#check @NumberField.quadraticSplittingSign
#check @NumberField.quadraticSplittingSign_eq_one_or
#check @NumberField.normalizedFactors_span_natCast_of_finrank_eq_two
#check @NumberField.quadraticSplittingSign_eq_one_iff
#check @NumberField.quadraticSplittingSign_eq_neg_one_iff
#check @NumberField.quadraticSplittingSign_eq_zero_iff
#check @NumberField.natCard_units_quotient_span_natCast

end QuadraticUnitsModConductorTest
