/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Ladder
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Checks for ladders in graphs

The `2 × 2` grid contains a ladder of length `1`, the whole grid. The `2 × 3` grid contains a
ladder of length `1` in its first two columns. The complete graph on four vertices contains no
ladder of length `1`. A ladder of length `3` whose four corners are joined to one hub vertex is
contained in the attached graph, and the `2 × 2` grid is, up to isomorphism, an attached ladder of
length `1`.
-/

open SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.Ladder

/-- The `2 × 2` grid contains a ladder of length `1`. -/
example : (pathGraph 2 □ pathGraph 2).ContainsLadder 1 :=
  -- No vertex has a neighbour outside the grid.
  (containsLadder_iff _ _).2 ⟨Embedding.refl, fun _ w _ hw => absurd ⟨w, rfl⟩ hw⟩

/-- The first two columns of the `2 × 3` grid form a ladder of length `1`. -/
example : (pathGraph 2 □ pathGraph 3).ContainsLadder 1 := by
  -- The vertices of the second column, its corners, are adjacent to the third column.
  refine (containsLadder_iff _ _).2
    ⟨⟨(Function.Embedding.refl (Fin 2)).prodMap Fin.castSuccEmb, fun {x y} => ?_⟩,
      fun x w h hw => ?_⟩
  · obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [boxProd_adj, pathGraph_adj]
  · obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := w
    have hw' : (j' : ℕ) = 2 := by
      by_contra hne
      exact hw ⟨(i', ⟨j', by omega⟩), by simp⟩
    fin_cases j
    · simp [boxProd_adj, pathGraph_adj, hw'] at h
      have h0 := congrArg Fin.val h.2
      simp at h0
      omega
    · simp

/-- The complete graph on four vertices contains no ladder of length `1`. -/
example : ¬ (⊤ : SimpleGraph (Fin 4)).ContainsLadder 1 := by
  -- Two opposite corners of the square are adjacent in it, but not in the grid.
  intro h
  obtain ⟨f, -⟩ := (containsLadder_iff _ _).1 h
  have h := f.map_adj_iff (v := (0, 0)) (w := (1, 1))
  have hne : f (0, 0) ≠ f (1, 1) := fun he => by simpa using f.injective he
  simp [boxProd_adj, pathGraph_adj, hne] at h

/-- A ladder of length `3` with its four corners joined to one hub vertex is contained in the
resulting graph. -/
example : (attachLadder (⊥ : SimpleGraph Unit) (fun _ _ => Set.univ) 3).ContainsLadder 3 :=
  containsLadder_attachLadder _ _ 3

/-- The `2 × 2` grid is isomorphic to `attachLadder R N 1` for some graph `R` and sets `N`. -/
example : ∃ (W : Type) (R : SimpleGraph W) (N : Fin 2 → Fin 2 → Set W),
    Nonempty ((pathGraph 2 □ pathGraph 2) ≃g attachLadder R N 1) :=
  containsLadder_iff_exists_iso_attachLadder.1
    ((containsLadder_iff _ _).2 ⟨Embedding.refl, fun _ w _ hw => absurd ⟨w, rfl⟩ hw⟩)

end MathlibExtTest.Combinatorics.SimpleGraph.Ladder
