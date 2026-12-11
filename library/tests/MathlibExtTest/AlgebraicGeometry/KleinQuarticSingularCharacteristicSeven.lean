/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.KleinQuarticSingularCharacteristicSeven

open MvPolynomial MetaMathlibExt

example : let f : MvPolynomial (Fin 3) ℚ := X 0 ^ 3 * X 1 + X 1 ^ 3 * X 2 + X 2 ^ 3 * X 0
    ¬ ∃ v : Fin 3 → ℚ, v ≠ 0 ∧ eval v f = 0 ∧ ∀ i, eval v (pderiv i f) = 0 :=
  fun h ↦ (by decide : (7 : ℚ) ≠ 0) ((klein_quartic_singular_characteristic_seven ℚ).1.mp h)
