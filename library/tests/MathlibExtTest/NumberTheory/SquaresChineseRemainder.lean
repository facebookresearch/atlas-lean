/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SquaresChineseRemainder

-- The zero residue is a square; nonunits are not discarded.
example : Nat.card {x : ZMod 12 // IsSquare x} =
    Nat.card {x : ZMod 3 // IsSquare x} * Nat.card {x : ZMod 4 // IsSquare x} :=
  ZMod.card_isSquare_mul_of_coprime (m := 3) (n := 4) (by decide) (by decide) (by decide)

-- The prime-power product at modulus one is empty, also for a negative target.
example : Nat.card {x : ZMod 1 // x ^ 2 = ((-7 : ℤ) : ZMod 1)} = 1 := by
  simpa using ZMod.card_sq_eq_intCast_eq_prod_primeFactors (m := 1) one_ne_zero (-7)

-- Modulo 12, checking only the underlying primes would miss the obstruction modulo 4.
example : ¬ ∃ x : ZMod 12, x ^ 2 = (3 : ℤ) := by
  intro h
  have h₄ := (ZMod.exists_sq_eq_intCast_iff_primeFactors (m := 12) (by decide) 3).mp h
    ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩⟩
  have hfac : Nat.factorization 12 2 = 2 := by
    rw [show 12 = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
  change ∃ x : ZMod (2 ^ (Nat.factorization 12 2)), x ^ 2 = (3 : ℤ) at h₄
  rw [hfac] at h₄
  exact (by decide : ¬ ∃ x : ZMod 4, x ^ 2 = (3 : ℤ)) h₄
