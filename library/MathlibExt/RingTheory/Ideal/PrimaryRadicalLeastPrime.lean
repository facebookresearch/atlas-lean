/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.IsPrimary
public import MathlibExt.Algebra.Ring.JacobsonCommutativity

open MathlibExt.Algebra.Ring.JacobsonCommutativity (IsPrimeIdeal)

namespace Ideal

private theorem isPrimeIdeal_toTwoSided_iff {R : Type*} [CommRing R] (P : Ideal R) :
    IsPrimeIdeal P.toTwoSided ↔ P.IsPrime := by
  simp only [IsPrimeIdeal, Ideal.isPrime_iff, ne_eq, ← TwoSidedIdeal.one_mem_iff,
    Ideal.eq_top_iff_one, Ideal.mem_toTwoSided]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h x y hxy
    exact h x y fun r => by
      rw [mul_comm x r, mul_assoc]
      exact P.mul_mem_left r hxy
  · intro h x y hxy
    exact h (by simpa only [mul_one] using hxy 1)

/-- The radical of a primary ideal `Q` in a commutative ring with identity is prime, contains `Q`,
and is contained in every prime ideal containing `Q`. -/
public theorem IsPrimary.isLeast_prime_radical {R : Type*} [CommRing R] {Q : Ideal R}
    (hQ : Q.IsPrimary) : IsLeast {P : Ideal R | IsPrimeIdeal P.toTwoSided ∧ Q ≤ P} Q.radical := by
  refine ⟨⟨(isPrimeIdeal_toTwoSided_iff _).2 (Ideal.isPrime_radical hQ), Ideal.le_radical⟩, ?_⟩
  intro P hP
  exact ((isPrimeIdeal_toTwoSided_iff P).1 hP.1).radical_le_iff.2 hP.2

end Ideal
