/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.ElGamal.PolynomialTime
import CSLibExtTest.Crypto.PublicKey.ElGamal.HomomorphismTests

/-!
# Tests for polynomial-time multiplication of ElGamal ciphertexts
-/

namespace Cslib.Crypto.PublicKey.ElGamal.PolynomialTimeTests

open Cslib.Complexity MetaMathlibExt BitstringEncoding HomomorphismTests

local instance instCodeC₅ : BitstringEncoding C₅ := ⟨c₅Code⟩

-- The input consists only of the two ciphertexts, with no public key or coins.
example : IsPolyTime (fun p : (C₅ × C₅) × (C₅ × C₅) => p.1 * p.2) :=
  (polynomialTime_homomorphism g₅ g₅_pow).2.1

-- A single evaluator built from a multiplier handles all public keys and modular wraparound.
example (mul : List Bool → List Bool) (hm : IsPolyTime mul)
    (h : ∀ x y : C₅, mul (bitEncode (x, y)) = bitEncode (x * y)) :
    ∃ eval : List Bool → List Bool, IsPolyTime eval ∧ ∀ (u m₁ m₂ : C₅), u ^ 5 = 1 →
      eval (bitEncode (encrypt g₅ u m₁ (4 : ZMod 5), encrypt g₅ u m₂ (1 : ZMod 5))) =
        bitEncode (encrypt g₅ u (m₁ * m₂) (0 : ZMod 5)) := by
  obtain ⟨eval, he, heval⟩ := exists_polyTime_ciphertextMul mul hm
  refine ⟨eval, he, fun u m₁ m₂ hu => ?_⟩
  rw [heval C₅ h, (polynomialTime_homomorphism g₅ g₅_pow).1 u hu]
  rfl

-- Order one and the empty element code are permitted.
local instance instCodeUnit : BitstringEncoding Unit where
  encode _ := []
  decode _ := some ()
  decode_encode _ := rfl

example : IsPolyTime (fun p : (Unit × Unit) × (Unit × Unit) => p.1 * p.2) :=
  (polynomialTime_homomorphism (q := 1) (1 : Unit) (by simp)).2.1

end Cslib.Crypto.PublicKey.ElGamal.PolynomialTimeTests
