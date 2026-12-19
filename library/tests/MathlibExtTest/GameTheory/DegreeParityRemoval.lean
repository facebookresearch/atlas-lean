/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DegreeParityRemoval
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-!
**A triangle, an isolated vertex, and a changing degree.**
On the triangle an odd-degree deletion is impossible despite its three edges. A lone isolated
vertex has a legal even-degree deletion but no odd-degree deletion. On the path with four
vertices an interior vertex not initially odd becomes eligible after its neighbor is erased.

Source: O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1),
arXiv:1304.7997v1 (30 April 2013), §1.1, Theorem 2 and §2.1, Theorem 6; the boundary and
move-set checks below are given here.
-/

namespace MathlibExtTest.GameTheory.DegreeParityRemoval

open MathlibExt.GameTheory.DegreeParityRemoval SimpleGraph Finset MetaMathlibExt.SpragueGrundy

private theorem terminal_zero (H : ImpartialGame) (h : H.moves H.start = ∅) :
    MetaMathlibExt.SpragueGrundy.Equiv H (nimHeap 0) := by
  obtain ⟨k, hk⟩ := sprague_grundy H
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · exact hk
  · obtain ⟨q, hq, _⟩ := (MetaMathlibExt.spragueGrundyValue_eq_mex_options H k hk).2 0 pos
    simp [h] at hq

private abbrev triangle : SimpleGraph (Fin 3) := ⊤

example : triangle.edgeFinset.card % 2 = 1 ∧
    MetaMathlibExt.SpragueGrundy.Equiv (game triangle true univ) (nimHeap 0) := by
  exact ⟨by decide, terminal_zero _ (by decide)⟩

example : (game (⊥ : SimpleGraph (Fin 1)) false univ).moves univ = {∅} ∧
    (game (⊥ : SimpleGraph (Fin 1)) true univ).moves univ = ∅ := by decide

example : (game (pathGraph 4) true univ).moves univ = {{1, 2, 3}, {0, 1, 2}} ∧
    (game (pathGraph 4) true univ).moves {1, 2, 3} = {{2, 3}, {1, 2}} := by decide

end MathlibExtTest.GameTheory.DegreeParityRemoval
