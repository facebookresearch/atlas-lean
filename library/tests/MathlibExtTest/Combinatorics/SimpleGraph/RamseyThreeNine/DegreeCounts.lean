/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.DegreeCounts

/-! # Preliminary floors and the cubic case -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example : EdgeBound 6 19 35 := preliminary 19
example : EdgeBound 6 20 42 := preliminary 20
example : EdgeBound 6 21 50 := preliminary 21
example : EdgeBound 6 22 59 := preliminary 22

example {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : Fintype.card V = 20) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7)
    (he : G.edgeFinset.card = 44) (v : V) (hv : G.degree v = 3) :
    11 ≤ ∑ x ∈ G.neighborFinset v, G.degree x := by
  have h := cubic20 hn ht hi he.le v hv
  have heq := delete_neighborhood_edges ht v
  change (Core G v).edgeFinset.card + _ = _ at heq
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
