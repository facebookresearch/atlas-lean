/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FortySevenPrimaryNormsForDiscriminantMinusTwentyThree

open Finset

example :
    Nat.card { xy : ℤ × ℤ // xy.1 ^ 2 + xy.1 * xy.2 + 6 * xy.2 ^ 2 = 47 ^ 6 } = 6 :=
  (MetaMathlibExt.forty_seven_primary_norms_for_discriminant_minus_twenty_three 6).2.2.1.trans
    (by decide +kernel)

example : (-43 : ℤ) ^ 2 + (-43) * 134 + 6 * 134 ^ 2 = 47 ^ 3 := by decide
