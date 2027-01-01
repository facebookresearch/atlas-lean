/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorRank

open MetaMathlibExt

-- The bound covers two independently of the parity of the second parameter.
example (L : LucasSequenceParams) (hu : ∀ n : ℕ, 0 < n → lucasU L n ≠ 0)
    (hcop : Int.gcd L.p L.q = 1) (n : ℕ) (hn : 0 < n) :
    (lucasU L n).natAbs.factorization 2 ≤ (lucasU L 12).natAbs.factorization 2 +
      (lucasU L (lucasRankOfAppearance L 2)).natAbs.factorization 2 + n.factorization 2 :=
  Somer.exponent_bound hu hcop Nat.prime_two hn
