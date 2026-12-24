/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MakaroDefs

/-! # Arrow directions and strict comparison in MAKARO -/

namespace CSLibExtTest.Complexity.NPComplete.MakaroDefs

open MetaMathlibExt.Complexity.NPComplete.Makaro

private abbrev board : MakaroInstance := ([[1, 0, 2]], [[0, 1, 0]])

private abbrev square (c : Fin 3) : Fin 1 × Fin 3 := (0, c)

example : PointsAt (arrow board (square 1)) (square 1) (square 2) := by
  unfold PointsAt
  decide

-- The two white neighbours both hold one, so a right arrow cannot be satisfied.
example : ¬ Solves board (fun _ => 1) := by
  intro hs
  obtain ⟨q, hp, -, hm⟩ := hs.2.2.1 (square 1) rfl
  have hne : square 0 ≠ q := by
    rintro rfl
    exact absurd hp (by unfold PointsAt; decide)
  have ha : (MetaMathlibExt.Complexity.NPComplete.DosunFuwari.grid 1 3).Adj (0, 1) (0, 0) := by
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
    decide
  exact (Nat.lt_irrefl 1) (hm (square 0) ha hne (by decide))

end CSLibExtTest.Complexity.NPComplete.MakaroDefs
