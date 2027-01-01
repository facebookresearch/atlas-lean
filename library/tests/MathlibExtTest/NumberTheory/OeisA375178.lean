/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA375178
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the odd multichoose-power supercongruence

These instances exercise the cubic and fifth-power sums at different prime power levels.
-/

namespace MathlibExtTest.NumberTheory.OeisA375178

open MathlibExt.NumberTheory.OeisA375178Wanted

example : Nat.ModEq (7 ^ 9) (oddMultichoosePowerSum 1 49) (oddMultichoosePowerSum 1 7) := by
  simpa using odd_multichoose_power_supercongruence_holds 1 2 7
    (by decide) (by decide) (by norm_num) (by decide)

example : Nat.ModEq (11 ^ 14) (oddMultichoosePowerSum 2 1331) (oddMultichoosePowerSum 2 121) := by
  simpa using odd_multichoose_power_supercongruence_holds 2 3 11
    (by decide) (by decide) (by norm_num) (by decide)

end MathlibExtTest.NumberTheory.OeisA375178
