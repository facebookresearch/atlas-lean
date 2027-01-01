/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceClassNumberSqrtNegPrimeCongrBernoulliEuler
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Tests for the imaginary quadratic class number congruences

The tests use quadratic fields of radicands `-7` and `-5`.
-/

namespace MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceClassNumberSqrtNegPrimeCongrBernoulliEuler

open Polynomial NumberField MetaMathlibExt
open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry

private noncomputable abbrev radicandPolynomial (p : ℕ) : ℚ[X] := X ^ 2 - C (-(p : ℚ))

private instance irreducibleRadicandPolynomial (p : ℕ) [Fact (0 < p)] :
    Fact (Irreducible (radicandPolynomial p)) :=
  ⟨irreducible_X_pow_sub_C_of_prime Nat.prime_two fun q ↦ by
    have hp : (0 : ℚ) < p := Nat.cast_pos.mpr Fact.out
    nlinarith [sq_nonneg q]⟩

private lemma degree_two (p : ℕ) [Fact (0 < p)] :
    Module.finrank ℚ (AdjoinRoot (radicandPolynomial p)) = 2 := by
  rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible (radicandPolynomial p)).ne_zero).finrank]
  exact natDegree_X_pow_sub_C (-(p : ℚ))

private lemma exists_root (p : ℕ) [Fact (0 < p)] :
    ∃ x : AdjoinRoot (radicandPolynomial p), x ^ 2 = -(p : AdjoinRoot (radicandPolynomial p)) := by
  refine ⟨AdjoinRoot.root _, ?_⟩
  have h := AdjoinRoot.mk_self (f := radicandPolynomial p)
  change AdjoinRoot.mk _ (X ^ 2 - C (-(p : ℚ))) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_natCast] at h
  exact sub_eq_zero.mp h

private instance positiveSeven : Fact (0 < (7 : ℕ)) := ⟨by decide⟩

private instance positiveFive : Fact (0 < (5 : ℕ)) := ⟨by decide⟩

example : (7 : ℤ) ∣ ((classNumber (AdjoinRoot (radicandPolynomial 7)) : ℚ) +
    2 * bernoulli 4).num := by
  exact (classNumber_sqrt_neg_prime_congr_bernoulli_euler 7 (by decide) (by decide)
    (AdjoinRoot (radicandPolynomial 7)) (degree_two 7) (exists_root 7)).1 (by decide)

example : (5 : ℤ) ∣ 2 * (classNumber (AdjoinRoot (radicandPolynomial 5)) : ℤ) + 1 := by
  have h := (classNumber_sqrt_neg_prime_congr_bernoulli_euler 5 (by decide) (by decide)
    (AdjoinRoot (radicandPolynomial 5)) (degree_two 5) (exists_root 5)).2 (by decide)
  change (5 : ℤ) ∣ 2 * (classNumber (AdjoinRoot (radicandPolynomial 5)) : ℤ) -
    chapter5EulerEven 1 at h
  have hE : chapter5EulerEven 1 = -1 := by
    rw [chapter5EulerEven_step 1 (by decide)]
    simp [chapter5EulerEven_zero]
  simpa [hE] using h

end MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceClassNumberSqrtNegPrimeCongrBernoulliEuler
