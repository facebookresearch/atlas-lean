/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourSquareOrbitsAtTwoSevenFifteenTwentyThreeAndSixtyFive

open MetaMathlibExt

example : Nat.card {v : Fin 4 → ℤ // (∑ i, v i ^ 2) = 65} = 672 :=
  four_square_orbits_at_two_seven_fifteen_twenty_three_and_sixty_five.2.2
