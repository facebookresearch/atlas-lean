/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Score

open MetaMathlibExt.Complexity.NPComplete.Kingdomino

/-- Counts are by color, not by color-and-crown pairs. -/
example : ceilingScore [(4, 0), (4, 2), (7, 1)] = 5 := by decide

/-- Two adjacent cells of color four with zero and two crowns score at least four. -/
example (p q : ℤ × ℤ) (h : boardGraph.Adj p q) :
    4 ≤ score [(p, 4, 0), (q, 4, 2)] := by
  apply (ceiling_le_score_iff (by simp [h.ne] :
    ([(p, 4, 0), (q, 4, 2)] : List PlacedCell).map Prod.fst |>.Nodup)).mpr
  intro c hc hz d hd _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
  rcases hc with rfl | rfl
  · exact (hz rfl).elim
  rcases hd with rfl | rfl
  · exact Relation.ReflTransGen.single ⟨⟨2, by simp⟩, ⟨0, by simp⟩, h.symm⟩
  · exact .refl
