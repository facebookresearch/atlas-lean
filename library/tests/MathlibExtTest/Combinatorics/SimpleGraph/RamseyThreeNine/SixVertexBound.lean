/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixVertexBound

/-! # The core catalogues and their edge floors -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example : RamseyThreeSeven.Certificate.BoundClass 5 15 26
    RamseyThreeSeven.Certificate.ThreeNine.c15 := classify15
example : RamseyThreeSeven.Certificate.BoundClass 5 16 33
    RamseyThreeSeven.Certificate.c16 := classify16
example : EdgeBound 5 16 32 := edgesFive 16
example : EdgeBound 5 17 40 := edgesFive 17

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
