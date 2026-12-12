/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.KroneckerCongruence

open ModularCurve Polynomial

/-- `Φ_p(X, X) ≡ 2X^{p+1} - X^{2p} - X^2 (mod p)`. -/
example (p : ℕ) [Fact p.Prime] (data : ModularPolynomialData p) :
    (data.Φ.map (mapRingHom (Int.castRingHom (ZMod p)))).eval X =
      (X ^ p - X) * (X - X ^ p) := by
  rw [data.map_zmod_eq p]
  simp
