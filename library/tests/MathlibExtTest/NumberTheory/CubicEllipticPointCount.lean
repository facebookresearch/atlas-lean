/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicEllipticPointCount

open WeierstrassCurve.Affine

-- One of Stein's printed counts, including infinity.
example :
    Nat.card (WeierstrassCurve.Affine.Point (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve.Affine (ZMod 17))) =
      18 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact card_cubic_eq_prime_add_one (p := 17) (by decide) (by decide) 1 (by decide)

-- The same argument does not require the constant coefficient to be one.
example :
    Nat.card (WeierstrassCurve.Affine.Point (⟨0, 0, 0, 0, 4⟩ : WeierstrassCurve.Affine (ZMod 11))) =
      12 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact card_cubic_eq_prime_add_one (p := 11) (by decide) (by decide) 4 (by decide)
