/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.ColoredArndtFixedLengthGrowth

/-! # Leading terms and small counts at even and odd lengths -/

namespace MetaMathlibExt

example : Asymptotics.IsEquivalent Filter.atTop (fun n => (coloredArndtCount n 2 : ℝ))
    (fun n => (n : ℝ) ^ 3 / 12) := by
  simpa only [show 2 * 2 - 1 = 3 by decide, show 2 / 2 = 1 by decide, pow_one,
    show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial], show (2 : ℝ) * 6 = 12 by norm_num]
    using coloredArndtCount_isEquivalent 2 (by decide)

example : Asymptotics.IsEquivalent Filter.atTop (fun n => (coloredArndtCount n 3 : ℝ))
    (fun n => (n : ℝ) ^ 5 / 240) := by
  convert coloredArndtCount_isEquivalent 3 (by decide) using 1; norm_num [Nat.factorial]

example : coloredArndtCount 3 2 = 2 ∧ coloredArndtCount 5 2 = 10 ∧
    coloredArndtCount 4 3 = 2 := by decide

end MetaMathlibExt
