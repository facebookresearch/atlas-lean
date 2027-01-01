/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.CyclicLower

/-! # The Ramsey property fails at order 35 -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example : ¬ _root_.SimpleGraph.classicalRamsey 3 9 35 := by
  intro h
  have he : _root_.SimpleGraph.graphRamsey 3 9 ≤ 35 := Nat.sInf_le h
  exact (by decide : ¬ 36 ≤ 35) (lower.trans he)

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
