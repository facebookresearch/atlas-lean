/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartiteHardness

/-!
# Tests for the reduction to STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS

The decision problem accepts the grid of a single edge and rejects the grid of the complete graph on
four vertices, which is well formed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    starThreeColorabilityPlanarBipartiteDec :=
  satDec_polyManyOneRed_starThreeColorabilityPlanarBipartite

private theorem accepts_grid {n m : ℕ} {e : ℕ → ℕ × ℕ}
    (he : ∀ r < m, (e r).1 < n ∧ (e r).2 < n ∧ (e r).1 ≠ (e r).2) :
    starThreeColorabilityPlanarBipartiteDec (bitEncode (grid n m e)) = true ↔
      ∃ c : ℕ → Fin 3, ∀ r < m, c (e r).1 ≠ c (e r).2 := by
  simp [starThreeColorabilityPlanarBipartiteDec, bitDecode_bitEncode, wellFormed, feasible_iff he]

/-- The grid of the edge `(0, 1)` has two used tiles, with 25 joins each. -/
example : (links 2 1 fun _ => (0, 1)).length = 2 * 25 * 6 := by decide +kernel

example : starThreeColorabilityPlanarBipartiteDec (bitEncode (grid 2 1 fun _ => (0, 1))) = true :=
  (accepts_grid (by simp)).mpr ⟨fun v => if v = 0 then 0 else 1, by simp⟩

/-- The edges of the complete graph on four vertices. -/
private def complete (r : ℕ) : ℕ × ℕ :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].getD r (0, 0)

example : WellFormed (grid 4 6 complete) ∧
    starThreeColorabilityPlanarBipartiteDec (bitEncode (grid 4 6 complete)) = false := by
  refine ⟨wellFormed, Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨c, hc⟩ := (accepts_grid (by decide)).mp h
  have key : ∀ x y z w : Fin 3, ¬(x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) := by decide
  exact key _ _ _ _ ⟨hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
    hc 4 (by decide), hc 5 (by decide)⟩

end MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite
