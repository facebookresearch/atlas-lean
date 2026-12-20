/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ClosedGeodetic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! # Intermediate geodetic nimbers and one-step interval coverage -/

open Finset SimpleGraph MathlibExt.GameTheory.ClosedGeodetic

-- Three unused labels on the left and six on the right: the value is 3 xor 6, not 9.
example : nimber (pathGraph 17) {3, 5, 10} = 5 := by
  exact path_position ({3, 5, 10} : Finset (Fin 17)) 3 10 (by decide) (by decide) (by decide)

-- The active short arc goes through coordinate zero, from 9 through 0 to 1.
example : nimber (cycleGraph 11) {0, 1, 9} = 3 := by
  exact cycle_arc (by decide) _ 9 1 (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide))

-- Both shortest paths from 11 to 5 count; a third selected point does not reopen the board.
example : nimber (cycleGraph 12) {11, 5, 3} = 0 :=
  antipodal (by decide) _ (a := 11) (x := 5) (by decide) (by decide) (by decide)

-- On an odd cycle three short gaps can cover the graph with no tied shortest path at all.
example : nimber (cycleGraph 7) {0, 2, 4} = 0 :=
  cycle_filled (by decide) (a := 0) (b := 2) (x := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private abbrev bip := completeBipartiteGraph (Fin 3) Bool

private def tab (a b : Fin 3 ⊕ Bool) :=
  if a = b then 0 else if a.isLeft = b.isLeft then 2 else 1

private lemma bip_dist (a b : Fin 3 ⊕ Bool) : bip.dist a b = tab a b := by
  by_cases eq : a = b
  · subst b; simp [tab]
  · by_cases same : a.isLeft = b.isLeft
    · rw [tab, ite_eq_right eq, ite_eq_left same, SimpleGraph.dist]
      have h : bip.edist a b = 2 := edist_eq_two_iff.mpr ⟨eq, by
        cases a <;> cases b <;> simp_all [bip, completeBipartiteGraph_adj], by
        cases a <;> cases b
        · exact ⟨.inr true, by constructor <;> exact Or.inl ⟨rfl, rfl⟩⟩
        · contradiction
        · contradiction
        · exact ⟨.inl 0, by constructor <;> exact Or.inr ⟨rfl, rfl⟩⟩⟩
      rw [h]; rfl
    · rw [tab, ite_eq_right eq, ite_eq_right same, dist_eq_one_iff_adj]
      cases a <;> cases b <;> simp_all [bip, completeBipartiteGraph_adj]

private lemma bip_legal (S : Finset (Fin 3 ⊕ Bool)) (x : Fin 3 ⊕ Bool) : Legal bip S x ↔
    x ∉ S ∧ ∀ a ∈ S, ∀ b ∈ S, tab a x + tab x b ≠ tab a b := by
  have pre (a b : Fin 3 ⊕ Bool) : bip.Reachable a b := by
    by_cases e : a = b
    · subst b; exact .refl _
    · exact Reachable.of_dist_ne_zero (by rw [bip_dist]; simp [tab, e]; split <;> decide)
  simp [Legal, pre, bip_dist]

-- This distinguishes one application of the geodesic-interval rule from iterated hull.
-- Both right vertices lie between the first two left vertices. The third left vertex is
-- still playable, although it lies on a shortest path between those two covered right vertices.
example :
    let S : Finset (Fin 3 ⊕ Bool) := {.inl 0, .inl 1}
    Legal bip S (.inl 2) ∧ ¬ Legal bip S (.inr true) ∧ ¬ Legal bip S (.inr false) ∧
      ¬ Legal bip {.inr true, .inr false} (.inl 2) := by
  dsimp only; simp [bip_legal, tab]
