/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlaisherOddBinomialCount

example : ((Finset.range (10+1)).filter fun k => Odd ((10:ℕ).choose k)).card = 4 := by
  rw [Nat.card_odd_choose]; decide
