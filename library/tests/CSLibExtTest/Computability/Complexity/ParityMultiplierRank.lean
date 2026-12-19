/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ParityMultiplierRank

/-! # The parity multiplier on the two sides of the rank threshold -/

namespace CSLibExtTest.ParityMultiplierRank

open ParityMultiplier Module

-- The strict cutoff is important: in width eight the middle layer costs 70 dimensions.
example : finrank (ZMod 3) (multiplierSpace 4) = 186 := by
  have h := rank_add_middle 4
  norm_num [Nat.choose] at h
  omega

-- Width ten is the first passing width: the rank 772 exceeds three quarters of 1024 by four.
example : finrank (ZMod 3) (multiplierSpace 5) = 772 := by
  have h := rank_add_middle 5
  norm_num [Nat.choose] at h
  omega

example : ¬ 3 * 2 ^ 8 ≤ 4 * finrank (ZMod 3) (multiplierSpace 4) := by
  exact fun h => (by decide : ¬ 5 ≤ 4) ((passes_iff 4).mp h)

example : finrank (ZMod 3) (multiplierSpace 0) = 0 := by
  have h := rank_add_middle 0
  simpa using h

end CSLibExtTest.ParityMultiplierRank
