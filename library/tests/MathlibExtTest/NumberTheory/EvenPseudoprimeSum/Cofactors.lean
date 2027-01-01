/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Cofactors

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : ∃ a b : ℕ, 49 = a * b ∧ 8 ≤ b ∧ b ≤ 7 * 8 :=
  splitSmooth (by decide) (by decide) (by
    intro q h
    have hq := Nat.prime_of_mem_primeFactors h
    have hd : q ∣ 7 ^ 2 := Nat.dvd_of_mem_primeFactors h
    exact Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow hd))

example (h : ∀ q ∈ Nat.primeFactors 49, Allowed q) : 49 % 8 = 1 ∨ 49 % 8 = 7 :=
  residue (by decide) h

example {m : ℕ} (h : IsEvenPseudoprime (2 * m)) (hp : 7 ∈ m.primeFactors)
    (hle : ∀ q ∈ m.primeFactors, q ≤ 7) : 2 * (m / 7) ≡ 1 [MOD orderOf (2 : ZMod 7)] :=
  (cofactor h hp hle).2.2.2

end MathlibExt.NumberTheory.EvenPseudoprimeSum
