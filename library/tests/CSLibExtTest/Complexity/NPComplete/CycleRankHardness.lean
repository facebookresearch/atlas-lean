/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CycleRankHardness

/-! # Tests of the reduction from VERTEX RANKING to CYCLE RANK -/

namespace MetaMathlibExt.Complexity.NPComplete.CycleRank

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cycleRankDec :=
  satDec_polyManyOneRed_cycleRank

-- Every edge gives two opposite arcs, and the bound is one less than the number of colors.
example : orient (3, [(0, 1), (2, 1)], 2) = (3, [(0, 1), (2, 1), (1, 0), (1, 2)], 1) := by decide

-- The number of colors must be positive and at most the number of vertices.
example : orient (2, [(0, 1)], 0) = noInstance := by decide
example : orient (2, [], 3) = noInstance := by decide
example : reduce [] = bitEncode noInstance := by decide

-- A loop and an edge listed in both directions stay malformed.
example : ¬ WellFormed (orient (1, [(0, 0)], 1)) := by unfold WellFormed; decide
example : ¬ WellFormed (orient (2, [(0, 1), (1, 0)], 2)) := by unfold WellFormed; decide

-- On a path with three vertices the two ends can share the smaller of two colors.
example : CycleRankFeasible (orient (3, [(0, 1), (2, 1)], 2)) := by
  let c : Fin 3 → Fin 2 := ![0, 1, 0]
  refine ((orient_correct (3, [(0, 1), (2, 1)], 2)).mp
    ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide⟩, c, ?_⟩).2
  intro u v p _ huv heq
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ b _ h p =>
    have middle : ∀ u v b : Fin 3, u ≠ v → c u = c v →
        u ≠ b ∧ ((u.val, b.val) ∈ [(0, 1), (2, 1)] ∨ (b.val, u.val) ∈ [(0, 1), (2, 1)]) →
          c u < c b := by decide
    exact ⟨b, by simp, middle u v b huv heq h⟩

-- In a triangle all colors differ, so its digraph has cycle rank two.
example : RankLE (arcs (⊤ : SimpleGraph (Fin 3))) 2 Finset.univ :=
  rankLE_univ_iff.mpr ⟨id, fun _ _ _ _ hne h => absurd h hne⟩

example : ¬ RankLE (arcs (⊤ : SimpleGraph (Fin 3))) 1 Finset.univ := by
  rw [rankLE_univ_iff]
  rintro ⟨c, hc⟩
  refine absurd (Fintype.card_le_of_injective c fun u v h => ?_) (by decide)
  by_contra hne
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj u v := hne
  obtain ⟨w, hw, hlt⟩ := hc hadj.toWalk hadj.isPath_toWalk hne h
  have : w = u ∨ w = v := by simpa using hw
  rcases this with rfl | rfl
  · exact hlt.false
  · exact hlt.ne h

end MetaMathlibExt.Complexity.NPComplete.CycleRank
