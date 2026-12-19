/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.SimpleGraph.TreeEndomorphismsExtremal
import Mathlib.Data.Fintype.Pi

open SimpleGraph
open MathlibExt.GraphTheory.TreeEndomorphismsExtremalOpenGardenProblem37305Wanted

private def endoFunctions {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    Finset (Fin m → Fin m) :=
  Finset.univ.filter fun f ↦ ∀ i j, G.Adj i j → G.Adj (f i) (f j)

private lemma endoFunctions_card {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    numEndomorphisms G = (endoFunctions G).card := by
  let e : (G →g G) ≃ (endoFunctions G : Type) := {
    toFun f := ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h ↦ f.map_adj h⟩⟩
    invFun f := ⟨f.1, fun h ↦ (Finset.mem_filter.mp f.2).2 _ _ h⟩
    left_inv f := DFunLike.ext _ _ fun _ ↦ rfl
    right_inv f := Subtype.ext rfl }
  rw [numEndomorphisms, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

example : numEndomorphisms (pathGraph 1) = 1 := by
  rw [endoFunctions_card]
  decide

example : numEndomorphisms (starGraph (0 : Fin 1)) = 1 := by
  rw [endoFunctions_card]
  decide

example : numEndomorphisms (pathGraph 2) = 2 := by
  rw [endoFunctions_card]
  decide

example : numEndomorphisms (pathGraph 3) = 6 := by
  rw [endoFunctions_card]
  decide

example : numEndomorphisms (pathGraph 4) = 16 := by
  rw [endoFunctions_card]
  decide

example : numEndomorphisms (starGraph (0 : Fin 4)) = 30 := by
  rw [endoFunctions_card]
  decide

example : numEndomorphisms (pathGraph 4) < numEndomorphisms (starGraph (0 : Fin 4)) := by
  rw [endoFunctions_card, endoFunctions_card]
  decide

example : treeEndomorphismsExtremal := treeEndomorphismsExtremal_holds

example : numEndomorphisms (pathGraph 4) ≤ numEndomorphisms (starGraph (0 : Fin 4)) :=
  (treeEndomorphismsExtremal_holds 3 _ (isTree_starGraph _)).1

-- A genuine short-arm case: one leaf meets the trivalent vertex, and two arms have length two.
example : numEndomorphisms (armsGraph (threeLengths 1 2 2)) = 156 := by
  rw [end_count_three]
  simp only [pathWalkCount_eq_exec]
  decide

example : numEndomorphisms (pathGraph 6) ≤ numEndomorphisms (armsGraph (threeLengths 1 2 2)) :=
  path_le_Y122
