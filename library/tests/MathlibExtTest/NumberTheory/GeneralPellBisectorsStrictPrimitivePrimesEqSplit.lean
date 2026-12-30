/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitivePrimesEqSplit
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for strictly primitive primes being the split primes

These tests apply the set equality in each of its three cases: at `d = 2` (the case
`d % 4 = 2`) to the split prime `7`, at `d = 17` (the case `d % 8 = 1`) to the even split
prime `2`, and at `d = 37` (the case `d % 8 = 5`, with the unit hypothesis kept as an
assumption) to the prime `3`. Both directions of the equality are used, as is the primality
part of membership. The number field and square root are hypotheses of the corollaries.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(a).
-/

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictPrimitivePrimesEqSplit

open MetaMathlibExt

private theorem two_squarefree : Squarefree (2 : ℤ) :=
  (by norm_num : Prime (2 : ℤ)).squarefree

private theorem seventeen_squarefree : Squarefree (17 : ℤ) :=
  (by norm_num : Prime (17 : ℤ)).squarefree

private theorem thirtyseven_squarefree : Squarefree (37 : ℤ) :=
  (by norm_num : Prime (37 : ℤ)).squarefree

/-- `7` splits in `ℚ(√2)`, since `3 ^ 2 - 2 * 1 ^ 2 = 7`. -/
example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 2) :
    ((Ideal.span {((7 : ℕ) : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  have h7 : 7 ∈ strictPrimitivePrimes 2 := by
    refine ⟨by norm_num, 1, by norm_num, 3, 1, ?_, ?_⟩
    · norm_num [Int.isCoprime_iff_gcd_eq_one]
    · norm_num
  rw [strictPrimitivePrimes_eq_split 2 (by norm_num) two_squarefree K hK s
    (by simpa using hs) (Or.inr (Or.inr (by norm_num)))] at h7
  exact h7.2

/-- A prime that splits in `ℚ(√2)` has a strictly primitive representation. -/
example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 2) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    ∃ l : ℕ, 0 < l ∧ ∃ x y : ℤ, IsCoprime x (2 * y) ∧ |x ^ 2 - 2 * y ^ 2| = (p : ℤ) ^ l := by
  have hmem : p ∈ strictPrimitivePrimes 2 := by
    rw [strictPrimitivePrimes_eq_split 2 (by norm_num) two_squarefree K hK s
      (by simpa using hs) (Or.inr (Or.inr (by norm_num)))]
    exact ⟨hp, hsplit⟩
  exact hmem.2

/-- `2` splits in `ℚ(√17)`, since `|1 ^ 2 - 17 * 1 ^ 2| = 2 ^ 4`. -/
example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 17) :
    ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  have h2 : 2 ∈ strictPrimitivePrimes 17 := by
    refine ⟨Nat.prime_two, 4, by norm_num, 1, 1, ?_, ?_⟩
    · exact isCoprime_one_left
    · norm_num
  rw [strictPrimitivePrimes_eq_split 17 (by norm_num) seventeen_squarefree K hK s
    (by simpa using hs) (Or.inl (by norm_num))] at h2
  exact h2.2

/-- `3` splits in `ℚ(√37)` when all units lie in `ℤ[√37]`, since `8 ^ 2 - 37 * 1 ^ 2 = 3 ^ 3`. -/
example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 37)
    (hunit : ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s}) :
    ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  have h3 : 3 ∈ strictPrimitivePrimes 37 := by
    refine ⟨by norm_num, 3, by norm_num, 8, 1, ?_, ?_⟩
    · norm_num [Int.isCoprime_iff_gcd_eq_one]
    · norm_num
  rw [strictPrimitivePrimes_eq_split 37 (by norm_num) thirtyseven_squarefree K hK s
    (by simpa using hs) (Or.inr (Or.inl ⟨by norm_num, hunit⟩))] at h3
  exact h3.2

/-- The composite `4` is not in `S(37)`, by the primality part of the right-hand side. -/
example (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = 37)
    (hunit : ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s}) :
    4 ∉ strictPrimitivePrimes 37 := by
  rw [strictPrimitivePrimes_eq_split 37 (by norm_num) thirtyseven_squarefree K hK s
    (by simpa using hs) (Or.inr (Or.inl ⟨by norm_num, hunit⟩))]
  intro h
  exact absurd h.1 (by norm_num)

end MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictPrimitivePrimesEqSplit
