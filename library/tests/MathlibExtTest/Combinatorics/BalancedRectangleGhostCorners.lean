/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BalancedRectangleGhostCorners
import Mathlib.Tactic

/-! # Corner trades in a binary directory

Here the table is rectangular and the reader retains signed contrasts instead of returning
individual bits. -/

namespace BalancedRectangleGhostCornersTest
open MathlibExt.Combinatorics.BalancedRectangleGhostCorners

example : corner ({true} : Finset Bool) ({false} : Finset Bool) true false = 1 ∧
    corner ({true} : Finset Bool) ({false} : Finset Bool) false true = -1 := by decide

end BalancedRectangleGhostCornersTest
