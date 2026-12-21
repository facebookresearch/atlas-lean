/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialPrimalityWitness
import MathlibExt.NumberTheory.PolynomialFermatCongruence
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # First coefficient witnesses and a pointwise false positive

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.5, Problem 2.6(1), p. 42, asks about formal polynomials. The following boundary cases and sample certificate counts are checked here. -/

namespace BinomialPrimalityWitnessTest
open NumberTheory.BinomialPrimalityWitness Polynomial

example : scan 15 1 14 = (some 3,3) ∧ scan 12 1 11 = (some 2,2) ∧
    scan 7 1 6 = (none,6) ∧ scan 9 1 2 = (none,2) := by decide +kernel

-- The witness can be any prime factor. Two different coefficients of the same row
-- recover two different divisors even when the modulus is not squarefree.
example : Nat.gcd 75 ((75 : ℕ).choose 3) = 25 ∧ Nat.gcd 75 ((75 : ℕ).choose 5) = 15 := by
  exact ⟨prime_slot (by decide) (by decide) (by decide),prime_slot (by decide) (by decide)
    (by decide)⟩

example : Matches 1 1 ∧ ¬ Nat.Prime 1 := ⟨Subsingleton.elim .., by decide⟩

-- The modulus 561 is composite but every residue passes the *pointwise* shift test.
-- This is not the formal test: its degree-three coefficient is already a witness.

set_option maxRecDepth 4096 in
example : (∀ x : ZMod 561, (x+1)^561 = x^561+1) ∧ ¬ Matches 561 561 ∧
    scan 561 1 560 = (some 3,3) := by
  have localCong (a p k : ℕ) (hp : p.Prime) (hk : 561 = (p - 1) * k + 1) : a^561 ≡ a [MOD p] := by
    let : Fact p.Prime := ⟨hp⟩
    apply (ZMod.natCast_eq_natCast_iff ..).mp; rw [Nat.cast_pow]
    by_cases h : (a : ZMod p) = 0
    · simp [h]
    · rw [hk, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow, one_mul]
  have fermat (x : ZMod 561) : x^561 = x := by
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 33 17)).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 11)).mp
        ⟨localCong x.val 3 280 (by decide) (by decide), localCong x.val 11 56 (by decide) (by decide)⟩,
        localCong x.val 17 35 (by decide) (by decide)⟩
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff (x.val^561) x.val 561).mpr h
  refine ⟨fun x ↦ by rw [fermat,fermat],fun h ↦ ?_,?_⟩
  · exact (by norm_num : ¬ Nat.Prime 561)
      ((Nat.prime_iff_polynomial_fermat_congruence 561 1 (by norm_num) (by norm_num)).mpr
        (by simpa [Matches] using h))
  · simpa only [show ¬ Nat.Prime 561 by norm_num, ite_false, show Nat.minFac 561 = 3 by norm_num]
      using scan_interior 561 (by norm_num)

end BinomialPrimalityWitnessTest
