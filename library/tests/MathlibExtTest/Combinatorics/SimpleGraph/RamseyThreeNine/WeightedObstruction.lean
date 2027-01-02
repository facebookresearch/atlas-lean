/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightedObstruction

/-! # Small checks of the weighted obstruction -/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

example : tally [(1, 3), (2, 5), (4, 7)] 5 3 % (2^20 - 1) = 5 := by decide
example : tally [(1, 3), (2, 5), (4, 7)] 0 3 % (2^20 - 1) = 15 := by decide
example : audit #[0, 0, 0] [] 6 2 3 = true := by decide
example : audit #[0, 0, 0] [] 7 2 3 = false := by decide

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
