/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BoundaryConnectivity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

open SimpleGraph SimpleGraph.BoundaryConnectivity

-- The first pair joins 0--1 and 1--2 in different pieces. Repeating the first state
-- instead leaves 2 isolated. This checks entries, not just counts of states.
private def first : State (Fin 3) := stateOf fun x => decide (x.val < 2)
private def second : State (Fin 3) := stateOf fun x => decide (x.val = 0)

example : matrix (Fin 3) ℤ first second = 1 ∧ matrix (Fin 3) ℤ first first ≠ 1 := by
  refine ⟨(entry_spec ..).mp (by decide +kernel), fun h => ?_⟩
  exact (show entry first first ≠ true by decide +kernel) ((entry_spec ..).mpr h)

example : (matrix (Fin 3) ℤ).det = -2 := by
  rw [← detEval_spec]; decide +kernel

-- Every state contributes over Q; one of the 15 states disappears modulo 3, and seven
-- disappear modulo 2. The two modular counts exercise independent prime thresholds.
example : (matrix (Fin 4) ℚ).rank = 15 := by rw [rank_zero]; decide +kernel
example : (matrix (Fin 4) (ZMod 3)).rank = 14 := by
  rw [← rankCount_spec (Fin 4) (ZMod 3) 3 (by decide)]; decide +kernel
example : (matrix (Fin 4) (ZMod 2)).rank = 8 := by rw [rank_two (Fin 4) (ZMod 2)]; decide +kernel

-- The four-label signed determinant is positive (the three-label one is negative).
example : (matrix (Fin 4) ℤ).det = 384 := by rw [← detEval_spec]; decide +kernel

example : detEval (Fin 1) = 1 ∧ rankCount (Fin 1) 2 = 1 := by decide +kernel

-- The entry test detects connectivity of actual pieces with a common three-port boundary.
example : (glue (realize first) (realize second) id id).Connected := by
  apply (glue_connected (realize first) (realize second) id id
    (fun x => ⟨x, .refl _⟩) (fun x => ⟨x, .refl _⟩)).mp
  rw [ports_realize, ports_realize, ← entry_spec]; decide +kernel

-- An isolated interior vertex changes whole-graph connectivity but not the join of port states.
private abbrev L := (⊥ : SimpleGraph (Fin 2))
private abbrev R := (⊥ : SimpleGraph (Fin 1))
private abbrev leftPort (_ : Fin 1) : Fin 2 := 0
private abbrev rightPort := id (α := Fin 1)

example : ports (glue L R leftPort rightPort) (Sum.inl ∘ leftPort) =
    join (ports L leftPort) (ports R rightPort) := ports_glue ..

example : matrix (Fin 1) ℤ (ports L leftPort) (ports R rightPort) = 1 ∧
    ¬(glue L R leftPort rightPort).Connected := by
  constructor
  · have unique (P : State (Fin 1)) : P = ⊤ := by
      apply (P.eq_top_iff_card_parts_eq_one Finset.univ_nonempty).mpr
      exact le_antisymm (by simpa using P.card_parts_le_card)
        (P.one_le_card_parts_of_nonempty Finset.univ_nonempty)
    apply (entry_spec ..).mp
    unfold entry; rw [decide_eq_true_eq]; exact fun S _ _ _ => unique S
  · intro connected
    obtain ⟨z, edge⟩ := connected.preconnected.exists_adj_of_nontrivial (Sum.inl (1 : Fin 2))
    cases z with
    | inl => exact edge
    | inr => obtain ⟨i, bad, _⟩ := edge; exact (by decide : (0 : Fin 2) ≠ 1) bad
