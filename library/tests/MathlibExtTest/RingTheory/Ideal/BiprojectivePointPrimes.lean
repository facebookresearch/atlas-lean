/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.BiprojectivePointPrimes

/-! # Tests for powers of ideals of points of the product of two projective lines -/

open MvPolynomial MathlibExt.RingTheory.BiprojectivePointPrimes
open scoped LinearAlgebra.Projectivization

namespace MathlibExtTest.RingTheory.Ideal.BiprojectivePointPrimes

#print axioms pow_iInf_le_iInf_pow

/-- Point primes of `ℙ¹ × ℙ¹` over `ℚ`, as in `pow_iInf_le_iInf_pow`. -/
private noncomputable def pointPrime (P : ℙ ℚ (Fin 2 → ℚ) × ℙ ℚ (Fin 2 → ℚ)) :
    Ideal (MvPolynomial (Fin 4) ℚ) :=
  Ideal.span {C (P.1.rep 1) * X 0 - C (P.1.rep 0) * X 1,
    C (P.2.rep 1) * X 2 - C (P.2.rep 0) * X 3}

-- A polynomial vanishing to first order at every point of `Z` has its `m`-th power in every
-- `m`-th power of a point prime of `Z`.
example (Z : Finset (ℙ ℚ (Fin 2 → ℚ) × ℙ ℚ (Fin 2 → ℚ))) (f : MvPolynomial (Fin 4) ℚ)
    (hf : ∀ P ∈ Z, f ∈ pointPrime P) (m : ℕ) (P : ℙ ℚ (Fin 2 → ℚ) × ℙ ℚ (Fin 2 → ℚ))
    (hP : P ∈ Z) : f ^ m ∈ pointPrime P ^ m := by
  have hf' : f ∈ ⨅ Q ∈ Z, pointPrime Q := by
    simp only [Submodule.mem_iInf]
    exact hf
  have h := pow_iInf_le_iInf_pow ℚ Z m (Ideal.pow_mem_pow hf' m)
  simp only [Submodule.mem_iInf] at h
  exact h P hP

-- For the empty set both sides are the whole ring.
example (m : ℕ) :
    (⨅ P ∈ (∅ : Finset (ℙ ℚ (Fin 2 → ℚ) × ℙ ℚ (Fin 2 → ℚ))), pointPrime P) ^ m ≤
      ⨅ P ∈ (∅ : Finset (ℙ ℚ (Fin 2 → ℚ) × ℙ ℚ (Fin 2 → ℚ))), pointPrime P ^ m :=
  pow_iInf_le_iInf_pow ℚ ∅ m

end MathlibExtTest.RingTheory.Ideal.BiprojectivePointPrimes
