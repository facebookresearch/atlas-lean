/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Blocks

/-! # Tests for expanding blocks of unequal lengths -/

open Equiv Equiv.Perm
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def lengths (i : Fin 2) := i.val + 3

private abbrev V := Block.Index lengths

private def tour (w : Perm (Fin 2)) : Prop :=
  let D : V → V → Prop := Block.Next (fun i j => j = i ∨ j = w i)
  ∃ u : Perm V, u.IsCycleOn Set.univ ∧ ∀ x, D x (u x) ∨ D (u x) x

private theorem contract (w : Perm (Fin 2)) :
    tour w ↔ ∃ a : Perm (Fin 2), (∀ i, a i = i ∨ a i = w i) ∧ a.IsCycleOn Set.univ := by
  simpa only [tour, mul_one] using Block.tour_iff (n := lengths) (by decide) 1 w (Equiv.refl V)
    (Block.Next (fun i j => j = i ∨ j = w i)) (by intros; rfl)

-- Leaving both blocks closed gives a cycle cover of lengths three and four.
example : ¬tour 1 := by
  intro h
  obtain ⟨a, ha, hc⟩ := (contract 1).mp h
  exact (hc.apply_ne (Set.nontrivial_univ_iff.mpr inferInstance) (Set.mem_univ 0))
    (by simpa using ha 0)

-- Exchanging the exits makes a tour.
example : tour (swap 0 1) := by
  apply (contract _).mpr
  refine ⟨swap 0 1, fun _ => .inr rfl, ?_⟩
  have he : ({0, 1} : Set (Fin 2)) = Set.univ := Set.eq_univ_of_forall (by decide)
  rw [← he]
  exact isCycleOn_swap
