/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.Cycle.FullCycleRoots
import Mathlib.GroupTheory.Perm.Fin

/-! # Full-cycle square roots and point deletion on small alphabets -/

open Equiv Equiv.Perm

private theorem fullRotate (n : ℕ) : (finRotate (n + 2)).IsCycleOn Set.univ := by
  have hs : {x | finRotate (n + 2) x ≠ x} = Set.univ := by
    ext x
    simp
  exact hs ▸ (isCycle_finRotate (n := n)).isCycleOn

-- On the empty alphabet, the full-cycle condition is vacuous and the identity has a square root.
example : (1 : Perm (Fin 0)).IsCycleOn Set.univ ∧ (∃! r : Perm (Fin 0), r ^ 2 = 1) :=
  ⟨isCycleOn_of_subsingleton _ _, 1, one_pow _, fun _ _ => Subsingleton.elim _ _⟩

-- The identity on one letter is a full cycle in the transitivity convention.
example : ∃! r : Perm (Fin 1), r ^ 2 = 1 :=
  (isCycleOn_of_subsingleton _ _).existsUnique_sq_eq_iff.mpr ⟨0, rfl⟩

-- The transposition has no root of any cycle type.
example : ¬ ∃ r : Perm (Fin 2), r ^ 2 = finRotate 2 := by
  rintro ⟨r, hr⟩
  obtain ⟨m, hm⟩ := (((fullRotate 0).sq_eq_iff r).mp hr).1
  simp only [Fintype.card_fin] at hm
  omega

-- On five letters the cube of the full cycle is the unique candidate, not the cycle itself.
example (r : Perm (Fin 5)) : r ^ 2 = finRotate 5 ↔ r = finRotate 5 ^ 3 := by
  simpa [show Odd 5 from ⟨2, rfl⟩] using (fullRotate 3).sq_eq_iff r

-- The four-cycle cannot even occur as a ratio of two full cycles.
example : ¬ ∃ p q : Perm (Fin 4),
    p.IsCycleOn Set.univ ∧ q.IsCycleOn Set.univ ∧ p * q⁻¹ = finRotate 4 := by
  rw [(fullRotate 2).exists_fullCycle_ratio_iff]
  decide

-- A deleted transposition collapses to a fixed point; a disjoint transposition is unchanged.
private def twoSwaps : Perm (Fin 5) := swap 0 2 * swap 1 3

example : ↑(twoSwaps.deletePoint 0 ⟨2, by decide⟩) = (2 : Fin 5) := by
  rw [deletePoint_apply]
  decide

example : ↑(twoSwaps.deletePoint 0 ⟨1, by decide⟩) = (3 : Fin 5) := by
  rw [deletePoint_apply]
  decide

-- In a five-cycle the predecessor jumps across the deleted letter to a *different* successor.
example : ↑((finRotate 5).deletePoint 2 ⟨1, by decide⟩) = (3 : Fin 5) := by
  rw [deletePoint_apply]
  decide
