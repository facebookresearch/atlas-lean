/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.UpperThirtySix

/-! # Upper bound for the Ramsey number -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example : _root_.SimpleGraph.graphRamsey 3 9 ≤ 36 := by
  rw [_root_.SimpleGraph.graphRamsey_eq_sInf]
  exact Nat.sInf_le upper

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
