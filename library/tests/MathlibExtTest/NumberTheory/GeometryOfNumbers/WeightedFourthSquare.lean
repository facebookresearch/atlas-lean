/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometryOfNumbers.WeightedFourthSquare

example : ∃ x y z w : ℕ, x^2+y^2+z^2+7*w^2 = 23 :=
  (Nat.universal_fourth_weight_iff (d := 7) (by decide)).mpr (by decide) 23
example : ¬∃ x y z w : ℕ, x^2+y^2+z^2+8*w^2 = 23 := by
  intro h
  exact absurd ((Nat.represented_fourth_weight_eight_iff 23).mp h) (by decide)
