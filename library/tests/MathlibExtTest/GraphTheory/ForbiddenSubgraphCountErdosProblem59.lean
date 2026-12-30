/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ForbiddenSubgraphCountErdosProblem59
import MathlibExt.GraphTheory.HexagonFreeCount.Multiplicity
import MathlibExt.GraphTheory.HexagonFreeCount.Trim
import Mathlib.Tactic.FinCases

/-!
# Tests for hexagon-free graph counting

The examples test partial-matching counts, the smallest odd-degree binary field, and a case in
which two distinct three-edge paths traverse the same undirected middle edge in opposite directions.
-/

open Finset SimpleGraph MathlibExt.GraphTheory.HexagonFreeCount

example : Fintype.card (BlockMatching.Code 0) = 1 := by rw [BlockMatching.count]; decide
example : Fintype.card (BlockMatching.Code 2) = 7 := by rw [BlockMatching.count]; decide

open MathlibExt.GraphTheory.ForbiddenSubgraphCountErdosProblem59Wanted

example : ¬ freeGraphCountExtremalExponent := freeGraphCountExtremalExponent_refuted

example : 6199668952527617 ^ 6 ≤ freeGraphCount (cycleGraph 6) 128 := BlockMatching.affine_lower 0

private def five : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ ¬(x = 3 ∧ y = 4 ∨ x = 4 ∧ y = 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

example : (cycleGraph 6).Free five := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_embedding f.toEmbedding
  simp at h

example : middles five 0 1 = {(2, 3), (3, 2), (2, 4), (4, 2)} := by
  apply Finset.ext
  rintro ⟨x, y⟩
  have hm : (x,y) ∈ middles five 0 1 ↔ PathMid five 0 1 x y := by
    classical
    exact Finset.mem_filter.trans (and_iff_right (mem_univ _))
  rw [hm]
  simp only [PathMid, five]
  fin_cases x <;> fin_cases y <;> decide
