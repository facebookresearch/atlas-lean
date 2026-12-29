/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.ElGamal.CCAInsecurity

/-!
# Tests for `CSLibExt.Crypto.PublicKey.ElGamal.CCAInsecurity`

* In the cyclic group of order `3`, `Multiplicative (ZMod 3)`, with generator `g = ofAdd 1`,
  `q = 3`, the messages `1` and `g` and `z = ofAdd 2`, the malleability adversary has CCA advantage
  `1/2`.
* In any group with an element `z ≠ 1`, ElGamal has an adversary with guessing advantage `1/2`.
-/

namespace CSLibExtTest.Crypto.PublicKey.ElGamalCCAInsecurity

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.ElGamal

example : ∃ A : PubCCAAdversary (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) Unit,
    pubCcaAdvantage (scheme 3 (Multiplicative.ofAdd (1 : ZMod 3))) A = 1 / 2 :=
  ⟨_, (not_cca_secure (q := 3) (Multiplicative.ofAdd (1 : ZMod 3)) (m₀ := 1)
    (m₁ := Multiplicative.ofAdd 1) (z := Multiplicative.ofAdd 2) (by decide)
    (by decide)).2.2.2.1⟩

example {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ} [NeZero q] (g z : G) (hz : z ≠ 1) :
    ∃ A : PubCCAAdversary G G (G × G) Unit, A.QueryBounded 1 ∧
      pubCcaAdvantage (scheme q g) A = 1 / 2 :=
  have h := not_cca_secure (q := q) g (m₀ := 1) (m₁ := z) (fun h => hz h.symm) hz
  ⟨_, h.1, h.2.2.2.1⟩

end CSLibExtTest.Crypto.PublicKey.ElGamalCCAInsecurity
