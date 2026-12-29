/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.CoreWeights

/-! # Excluding a five-row extension of the fourth 21-vertex core -/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

example {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) (hd : G.degree v = 5)
    (L : Labels G (Gᶜ.neighborFinset v) core21_3)
    (sizes : ∀ x ∈ G.neighborFinset v, let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      3 ≤ s.card ∧ s.card ≤ 6)
    (budget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ 24)
    (cut : ∀ s ⊆ Gᶜ.neighborFinset v, G.IsIndepSet s →
      s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ 7) :
    False :=
  blocked21_3.elim ht v hd L sizes budget cut

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
