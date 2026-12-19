/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerResidues.FourthPowersModTwoPowers

example : Nat.card {x : (ZMod 32)ˣ // x ^ 4 = 1} = 8 := by
  simpa using ZMod.card_unit_fourth_powers 1 1
