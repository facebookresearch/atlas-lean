/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Valuation.FrobeniusRootsOfUnity

#check @ValuationSubring.IsFrobeniusAt.apply_of_pow_eq_one
#check @ValuationSubring.LiesOverPrime.eq_of_liesOverPrime

-- The identity is a Frobenius at `1` for every valuation subring, and fixes every root of unity
-- whose order is a unit.
example {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L) {n : ℕ}
    (hn : (n : L) ∉ A.nonunits) {ζ : L} (hζ : ζ ^ n = 1) :
    (1 : L ≃ₐ[K] L) ζ = ζ ^ 1 :=
  ValuationSubring.IsFrobeniusAt.apply_of_pow_eq_one
    ⟨(A.decompositionSubgroup K).one_mem, fun x => by rw [pow_one]; exact one_smul _ x⟩ hn hζ

-- A valuation subring lying over `2` does not lie over `3`.
example {L : Type*} [Field L] (A : ValuationSubring L) (h2 : A.LiesOverPrime 2) :
    ¬ A.LiesOverPrime 3 := fun h3 =>
  absurd (h2.eq_of_liesOverPrime Nat.prime_two Nat.prime_three h3) (by norm_num)
