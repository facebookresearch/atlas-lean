/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.InducedPathColoring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open SimpleGraph Finset

-- The pentagon contains a spanning path, but it has no *induced* five-vertex path: the
-- image of its first vertex would have to have two neighbors mapping back to the same index.
private lemma no_induced_five : ¬pathGraph 5 ⊴ cycleGraph 5 := by
  rintro ⟨e⟩
  have onto := Finite.surjective_of_injective e.injective
  obtain ⟨i, hi⟩ := onto (e 0 + 1)
  obtain ⟨j, hj⟩ := onto (e 0 - 1)
  have edges : ∀ x : Fin 5, (cycleGraph 5).Adj x (x + 1) ∧ (cycleGraph 5).Adj x (x - 1) := by
    decide +kernel
  have hi' := e.map_rel_iff.mp (hi.symm ▸ (edges (e 0)).1)
  have hj' := e.map_rel_iff.mp (hj.symm ▸ (edges (e 0)).2)
  rw [pathGraph_adj] at hi' hj'
  have ij : i = j := Fin.ext (by simp only [Fin.val_zero] at hi' hj'; omega)
  exact (by decide : ∀ x : Fin 5, x + 1 ≠ x - 1) _ (hi.symm.trans (ij ▸ hj))

private lemma pentagon_clique : (cycleGraph 5).cliqueNum = 2 := by
  obtain ⟨s, hs⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
  have upper := (by decide +kernel : ∀ s : Finset (Fin 5), (cycleGraph 5).IsClique s → s.card ≤ 2)
    s hs.isClique
  have edge : (cycleGraph 5).IsClique ({0, 1} : Finset (Fin 5)) := by decide
  have lower := edge.card_le_cliqueNum; have := hs.card_eq
  rw [show ({0, 1} : Finset (Fin 5)).card = 2 by decide] at lower; omega

private lemma pentagon_chromatic : (cycleGraph 5).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩

-- The numerical bound for t=5 is attained; replacing induced containment by containment
-- would lose this example completely.
example : pathGraph 5 ⊑ cycleGraph 5 ∧ ¬pathGraph 5 ⊴ cycleGraph 5 ∧
    (cycleGraph 5).chromaticNumber = ((5 - 2 : ℕ) ^ ((cycleGraph 5).cliqueNum - 1) : ℕ) := by
  refine ⟨.of_le pathGraph_le_cycleGraph, no_induced_five, le_antisymm
    (chromaticNumber_le_of_no_inducedPath (by decide : 4 ≤ 5) no_induced_five) ?_⟩
  rw [pentagon_clique, pentagon_chromatic]; decide

-- With t=4 every chosen vertex starts an induced P₄. Increasing t to 5 changes strict
-- excess over the local threshold into equality, and there is no P₅ at all.
example (x : Fin 5) : ∃ p : pathGraph 4 ↪g cycleGraph 5, p 0 = x := by
  refine connected_cycleGraph_add_one.exists_rooted_inducedPath_of_not_colorable (a := 1)
    (by decide) (by decide) ?_ ?_ x
  · intro v; apply colorable_one_iff.mpr; apply eq_bot_iff_forall_not_adj.mpr
    intro i j h
    have independent : ∀ v i j : Fin 5,
        (cycleGraph 5).Adj v i → (cycleGraph 5).Adj v j → ¬(cycleGraph 5).Adj i j := by decide
    exact independent v i j i.property j.property h
  · intro colored; have le := colored.chromaticNumber_le
    rw [pentagon_chromatic] at le; exact (by decide : ¬(3 : ℕ∞) ≤ 2) le

-- The lower endpoint t=4 of the improved formula matters: K₃ excludes induced P₃ but
-- requires three colors rather than (3-2)^(3-1)=1.
example : ¬pathGraph 3 ⊴ (⊤ : SimpleGraph (Fin 3)) ∧
    ¬(⊤ : SimpleGraph (Fin 3)).Colorable ((3 - 2)^(3 - 1)) := by
  constructor
  · rintro ⟨e⟩
    have bad := e.map_rel_iff.mp (show (⊤ : SimpleGraph (Fin 3)).Adj (e 0) (e 2) from
      e.injective.ne (by decide))
    exact (by decide : ¬(pathGraph 3).Adj 0 2) bad
  · intro h; have le := h.chromaticNumber_le; rw [chromaticNumber_top, Fintype.card_fin] at le
    exact (by decide : ¬(3 : ℕ∞) ≤ 1) le
