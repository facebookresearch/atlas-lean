/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.TreeSquareRoot
import Mathlib.Combinatorics.SimpleGraph.Star

namespace TreeSquareRootTest
open SimpleGraph SimpleGraph.TreeSquareRoot

private abbrev P := pathGraph 5
private instance instDecidableRelPSquareAdj : DecidableRel P.square.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (P.Adj x y ∨ ∃ z, P.Adj x z ∧ P.Adj z y)))
private abbrev left : Finset (Fin 5) := {0, 1, 2}
private abbrev middle : Finset (Fin 5) := {1, 2, 3}
private abbrev right : Finset (Fin 5) := {2, 3, 4}

-- Three maximal cliques form a path in the recovered core. The nonconsecutive cliques
-- meet at vertex 2, but that one-point intersection must not create an extra edge.
example : inventory P.square = {left, middle, right} := by decide +kernel
private abbrev L : ↥(inventory P.square) := ⟨left, by decide +kernel⟩
private abbrev M : ↥(inventory P.square) := ⟨middle, by decide +kernel⟩
private abbrev R : ↥(inventory P.square) := ⟨right, by decide +kernel⟩
example : (tableCore P.square).Adj L M ∧ (tableCore P.square).Adj M R ∧
    ¬ (tableCore P.square).Adj L R := by
  change (_ ≠ _ ∧ 1 < (left ∩ middle).card) ∧ (_ ≠ _ ∧ 1 < (middle ∩ right).card) ∧
    ¬ (_ ≠ _ ∧ 1 < (left ∩ right).card)
  decide +kernel
example : leafCount P.square L = 1 ∧ leafCount P.square M = 0 ∧ leafCount P.square R = 1 := by
  decide +kernel
example : Nonempty (rebuild P.square ≃g P) := rebuild_correct (isTree_pathGraph.mpr (by decide))
  (by decide)
example : recognize P.square = true :=
  (recognize_iff _).mpr ⟨P, isTree_pathGraph.mpr (by decide), rfl⟩

-- Changing the center of a four-vertex star changes the labeled tree, not the square.
private theorem star_sq (c : Fin 4) : (starGraph c).square = ⊤ := by
  ext x y; change _ ↔ x ≠ y; refine ⟨fun h => h.1, ?_⟩; intro xy
  refine ⟨xy, ?_⟩; by_cases xc : x = c
  · exact Or.inl (starGraph_adj.mpr ⟨xy, Or.inl xc⟩)
  · by_cases yc : y = c
    · exact Or.inl (starGraph_adj.mpr ⟨xy, Or.inr yc⟩)
    · exact Or.inr ⟨c, starGraph_adj.mpr ⟨xc, Or.inr rfl⟩,
        starGraph_adj.mpr ⟨Ne.symm yc, Or.inl rfl⟩⟩
example : (starGraph (0 : Fin 4)).square = (starGraph (1 : Fin 4)).square :=
  (star_sq 0).trans (star_sq 1).symm
example : starGraph (0 : Fin 4) ≠ starGraph 1 := by
  intro eq
  have a : (starGraph (0 : Fin 4)).Adj 0 2 := by decide
  rw [eq] at a; exact (by decide : ¬ (starGraph (1 : Fin 4)).Adj 0 2) a

-- A three-vertex path is a tree but is not the square of any tree.
example : recognize (⊤ : SimpleGraph (Fin 3)) = true := by decide +kernel
example : recognize (pathGraph 3) = false := by decide +kernel
example : ¬ ∃ T : SimpleGraph (Fin 3), T.IsTree ∧ T.square = pathGraph 3 := by
  rw [← recognize_iff]; decide +kernel
example : recognize (⊥ : SimpleGraph (Fin 0)) = false ∧
    recognize (⊥ : SimpleGraph (Fin 1)) = true ∧ recognize (pathGraph 2) = true ∧
    recognize (⊥ : SimpleGraph (Fin 2)) = false := by decide +kernel

end TreeSquareRootTest
