/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.RuleProfiles
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Go.KomiExamples

theorem zero_points : (Rules.areaPskNoSuicide (komi := 0)).komi2 = 0 := by
  decide

theorem six_and_half_points : (Rules.areaPskNoSuicide (komi := 6.5)).komi2 = 13 := by
  decide +kernel

/-- Chinese 3.75 zi corresponds to 7.5 points. -/
theorem seven_and_half_points : (Rules.areaPskNoSuicide (komi := 7.5)).komi2 = 15 := by
  decide +kernel

#print axioms zero_points
#print axioms six_and_half_points
#print axioms seven_and_half_points
end Go.KomiExamples
