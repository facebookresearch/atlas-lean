/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.CoreCuts

/-! # Degree and independence after deletion -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) {x y v : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hne : x ≠ y)
    (hd : G.degree x = 3) (he : G.degree y = 3) :
    Fintype.card V ≤ 15 := by
  obtain ⟨ht', hi', hc⟩ := joint ht hi hx hy hne
  have h := _root_.SimpleGraph.card_lt_nine_of_cliqueFree_three_four ht' hi'
  change Fintype.card ↥(Gᶜ.neighborFinset x ∩ Gᶜ.neighborFinset y : Finset V) < 9 at h
  rw [Fintype.card_coe] at h
  omega

example {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (v : V) (hd : G.degree v = 3) (hmin : ∀ y, 3 ≤ G.degree y)
    (h : G.edgeFinset.card ≤ (Core G v).edgeFinset.card + 10) :
    2 ≤ ((G.neighborFinset v).filter fun y => G.degree y < 4).card := by
  have := cheapNeighbors ht v hd hmin 1
  rw [show 3 + 1 = 4 by rfl] at this
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
