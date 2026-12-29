/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.TwentyVertexBound

/-! # The twenty-vertex bound and equality case -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example : EdgeBound 6 20 44 := edges20

example {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : Fintype.card V = 20) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7)
    (he : G.edgeFinset.card = 44) :
    RamseyThreeSeven.Certificate.InClass G RamseyThreeSeven.Certificate.ThreeNine.c20 :=
  classify20 G hn ht hi he.le

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
