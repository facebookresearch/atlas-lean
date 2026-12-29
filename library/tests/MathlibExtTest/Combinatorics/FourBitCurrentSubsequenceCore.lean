/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourBitCurrentSubsequenceCore
import Mathlib.Tactic

/-! # Ordered subsequences forced by four-read directionality

The deterministic subsequence constraint for a cyclic bit tape is proved here. -/

namespace FourBitCurrentSubsequenceCoreTest
open MathlibExt.Combinatorics.FourBitCurrentSubsequenceCore

example : let w := [false, false, false, true, false, true, true, false, false,
      true, false, true, true]
    scan 3 w = (3, 2) ∧ (pattern 0 12).Sublist w := by decide

end FourBitCurrentSubsequenceCoreTest
