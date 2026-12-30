/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerfectExpertDeferral
import Mathlib.Tactic

open MathlibExt.GameTheory.PerfectExpertDeferral

example : Forces 3 true 2 7 ∧ ¬Forces 3 true 2 6 := by
  change Forces 3 true (1 + 1) 7 ∧ ¬Forces 3 true (1 + 1) 6
  rw [threshold, threshold]; decide
