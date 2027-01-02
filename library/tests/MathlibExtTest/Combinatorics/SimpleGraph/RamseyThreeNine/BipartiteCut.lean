/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.BipartiteCut

/-! # A part in a dense graph with degree bound four -/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

example {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V}
    (ht : G.CliqueFree 3) (hn : H.card = 8) (hu : ∀ x ∈ H, (H.filter (G.Adj x)).card ≤ 4)
    (he : 28 ≤ (Rel.interedges G.Adj H H).card) :
    ∃ B ⊆ H, G.IsIndepSet B ∧ B.card = 4 := by
  obtain ⟨B, hs, hb, hc, h⟩ := dense_eight ht hn (fun x hx => (hu x hx).trans (by decide)) he
  have hh := h.trans (count_le (fun x hx => hu x (hs hx)))
  exact ⟨B, hs, hb, by omega⟩

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
