/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.InducedCuts

/-! # Disjoint non-neighbors of a four-set -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7) {s t : Finset V}
    (hs : G.IsIndepSet s) (hd : Disjoint s t) (hc : s.card = 4) (hn : t.card = 12) :
    7 ≤ (Rel.interedges G.Adj s t).card := by
  have ord : OrderBound 2 6 :=
    fun _ h i => _root_.SimpleGraph.card_lt_six_of_cliqueFree_three_three h i
  have := count_cut ord ht hi hs hd (by omega)
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
