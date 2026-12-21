/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne

/-! # Tests for `MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne` -/

namespace MathlibExtTest.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne

open MetaMathlibExt

-- The least admissible base satisfies the congruence, so its repunits contain
-- infinitely many Riesel numbers.
example : {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧
    N = repstring 16518444216571 1 0 t ∧ IsRieselNumber N}.Infinite :=
  infinite_riesel_repunits_mod_two_pow_64_sub_one (b := 16518444216571) (by decide)

-- The next admissible base `16518444216571 + (2 ^ 64 - 1)` is even, so it exercises the
-- even-base parity branch; its repunits also contain infinitely many Riesel numbers.
example : {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧
    N = repstring 18446760592153768186 1 0 t ∧ IsRieselNumber N}.Infinite :=
  infinite_riesel_repunits_mod_two_pow_64_sub_one (b := 18446760592153768186) (by decide)

private def coveringPrime (j : ℕ) : ℕ := [3, 5, 17, 257, 65537, 641][j - 1]?.getD 0

-- This odd residue representative is −1 modulo P and 1 modulo q.
private def sampleResidue : ℕ := 21382107400956509849

example : sampleResidue % 2 = 1 ∧ sampleResidue ≡ 2753074036094 [MOD 2753074036095] ∧
    sampleResidue ≡ 1 [MOD 6700417] := by decide

-- Check proper divisors on a full period for these residues, independently of the theorem.
example : ∀ r : Fin 64,
    let a := sampleResidue * 2 ^ (r : ℕ) - 1
    (6700417 ∣ a ∧ 6700417 < a) ∨ ∃ j : Fin 6,
      coveringPrime (j + 1) ∣ a ∧ coveringPrime (j + 1) < a := by
  decide

-- The repunit residue in each of the three cases, using q = 7. The lengths are
-- respectively unrestricted positive, 1 modulo 7, and 1 modulo the order 2 of −1.
example : ((14 ^ 3 - 1) / (14 - 1) : ℕ) = 211 ∧ 211 ≡ 1 [MOD 7] := by decide
example : ((8 ^ 15 - 1) / (8 - 1) : ℕ) ≡ 1 [MOD 7] := by decide
example : ((6 ^ 3 - 1) / (6 - 1) : ℕ) = 43 ∧ 43 ≡ 1 [MOD 7] := by decide

-- Reduce the primitive-divisor check to a decidable quantifier over earlier indices.
private theorem primitive_of_checked {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hd : (p : ℤ) ∣ (2 : ℤ) ^ m - 1)
    (h : ∀ s : Fin m, 1 ≤ (s : ℕ) → ¬ (p : ℤ) ∣ (2 : ℤ) ^ (s : ℕ) - 1) :
    IntegerSequence.IsPrimitivePrimeDivisor (fun s => (2 : ℤ) ^ s - 1) m p :=
  IntegerSequence.isPrimitivePrimeDivisor_iff.mpr
    ⟨hp, hm, hp.two_le, hd, fun s hs hsm => h ⟨s, hsm⟩ hs⟩

private theorem coveringPrimitive (j : ℕ) (hj : j ∈ Finset.Icc 1 6) :
    IntegerSequence.IsPrimitivePrimeDivisor (fun s => (2 : ℤ) ^ s - 1) (2 ^ j) (coveringPrime j) := by
  obtain ⟨hj1, hj6⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;> refine primitive_of_checked (by decide) ?_ (by decide) (by decide) <;>
    norm_num [coveringPrime]

private theorem extraPrimitive :
    IntegerSequence.IsPrimitivePrimeDivisor (fun s => (2 : ℤ) ^ s - 1) (2 ^ 6) 6700417 :=
  primitive_of_checked (by decide) (by norm_num) (by decide) (by decide)

-- Client of the general theorem in case (i): the base is 0 modulo q.
example : {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧
    N = repstring 7755690373231296691 1 0 t ∧ IsRieselNumber N}.Infinite :=
  infinite_riesel_repunits_of_primitive_divisors 6 coveringPrime coveringPrimitive 6700417
    extraPrimitive (by decide) _ (by decide) (by decide) (Or.inl (by decide))

-- Client in case (ii), with the even base P * q + 1.
example : {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧
    N = repstring 18446744073709551616 1 0 t ∧ IsRieselNumber N}.Infinite :=
  infinite_riesel_repunits_of_primitive_divisors 6 coveringPrime coveringPrimitive 6700417
    extraPrimitive (by decide) _ (by decide) (by decide) (Or.inr (Or.inl (by decide)))

-- Client in case (iii): the base is −1 modulo q, of order two, coprime to P.
example : {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧
    N = repstring 15511380746462593381 1 0 t ∧ IsRieselNumber N}.Infinite := by
  refine infinite_riesel_repunits_of_primitive_divisors 6 coveringPrime coveringPrimitive 6700417
    extraPrimitive (by decide) _ (by decide) (by decide) (Or.inr (Or.inr ⟨by decide, by decide, ?_⟩))
  let : Fact (1 < 6700417) := ⟨by decide⟩
  have hb : ((15511380746462593381 : ℕ) : ZMod 6700417) = -1 := by decide
  rw [hb, orderOf_neg_one]
  suffices ringChar (ZMod 6700417) = 6700417 by rw [this]; decide
  exact ringChar.eq (ZMod 6700417) 6700417

end MathlibExtTest.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne
