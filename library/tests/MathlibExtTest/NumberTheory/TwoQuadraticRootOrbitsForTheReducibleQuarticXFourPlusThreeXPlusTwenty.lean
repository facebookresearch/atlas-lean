/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoQuadraticRootOrbitsForTheReducibleQuarticXFourPlusThreeXPlusTwenty

open MetaMathlibExt IntermediateField

example {K : Type*} [Field K] [CharZero K] (a b : K) (A : a ^ 2 = -7) (B : b ^ 2 = -11)
    (gen : ℚ⟮a, b⟯ = ⊤) : IsKleinFour (K ≃ₐ[ℚ] K) :=
  (two_quadratic_root_orbits_for_the_reducible_quartic_x_four_plus_three_x_plus_twenty
    a b A B gen).2.2.2.2.2.1
