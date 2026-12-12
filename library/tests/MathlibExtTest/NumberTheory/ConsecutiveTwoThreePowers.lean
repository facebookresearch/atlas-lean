/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveTwoThreePowers

example : 3 ^ 2 = 2 ^ 3 + 1 ∨ 2 ^ 3 = 3 ^ 2 + 1 :=
  ((Nat.consecutive_two_three_powers 3 2).mpr (by decide)).symm
