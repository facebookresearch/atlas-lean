/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.EdgeInequalities

/-! # Small edge bounds -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example : EdgeBound 4 9 7 := edgesFour 9
example : EdgeBound 5 13 15 := edgesFiveSmall 13
example : EdgeBound 5 15 25 := edgesFiveSmall 15
example : OrderBound 6 23 := orderSix

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
