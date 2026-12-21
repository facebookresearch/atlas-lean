/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.VertexNaming
import Mathlib.Tactic

/-!
**Two openings with different winners on the same board.**
On three vertices per side, two left vertices share only the first right neighbor; the
third left vertex is joined to the remaining two right vertices. Opening at one of the
first two forces the shared right neighbor; naming the other left vertex then ends play.
Opening at the third left vertex instead lets the second player win. On the empty board the
second player wins without a move.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, for the path game; these independent
boards, contrasting openings and empty-board checks are verified here. -/

namespace MathlibExtTest.GameTheory.VertexNaming

open MathlibExt.GameTheory.VertexNaming Finset

private def adj (a b : Fin 3) : Prop := if a = 2 then b ≠ 0 else b = 0

private theorem winOne (allow : Fin 3 → Prop) (ok : allow 1) : FirstForces adj univ univ allow := by
  apply FirstForces.name 1 (mem_univ _) ok; intro y _ edge
  have eq : y = 0 := by simpa [adj] using edge
  subst y; apply FirstForces.name 0 (by decide) (by simp [adj]); intro z fresh edge
  have eq : z = 0 := by simpa [adj] using edge
  exact ((mem_erase.mp fresh).1 eq).elim

example : ¬ Perfect adj univ univ ∧ FirstForces adj univ univ (· = 1) ∧
    SecondForces adj univ univ (· = 2) := by
  refine ⟨(winner_iff rfl).2.mp (winOne _ trivial), winOne _ rfl, ?_⟩
  rw [SecondForces.eq_1]; rintro _ _ rfl
  refine ⟨1, mem_univ _, by simp [adj], ?_⟩
  rw [SecondForces.eq_1]; intro x fresh edge
  have := (mem_erase.mp fresh).1
  simp [adj, this] at edge

example : let E := fun (x y : Fin 2) => x = y
    ∀ x ∈ (univ : Finset (Fin 2)), ∃ y ∈ (univ : Finset (Fin 2)), E x y ∧
      SecondForces E (univ.erase x) (univ.erase y) (fun z => E z y) := by
  intro E x _; refine ⟨x, mem_univ _, rfl, ?_⟩
  rw [SecondForces.eq_1]; rintro z hz edge
  exact ((mem_erase.mp hz).1 edge).elim

example (E : ℕ → ℕ → Prop) : Perfect E ∅ ∅ ∧ SecondForces E ∅ ∅ (fun _ => True) := by
  have perfect : Perfect E ∅ ∅ := ⟨∅, ⟨by simp, by simp, by simp⟩, by simp, by simp⟩
  exact ⟨perfect, (winner_iff rfl).1.mpr perfect⟩

end MathlibExtTest.GameTheory.VertexNaming
