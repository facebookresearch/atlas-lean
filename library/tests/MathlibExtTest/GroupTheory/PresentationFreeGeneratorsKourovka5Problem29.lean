/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.FreeGroup.Reduce
import MathlibExt.GroupTheory.PresentationFreeGeneratorsKourovka5Problem29

/-!
# Consequences of the theorem on free generators in a presentation (Kourovka Problem 5.29)
-/

open MathlibExt.GroupTheory.PresentationFreeGeneratorsKourovka5Problem29Wanted

/-- In a group with two generators and one relator, one of the generators has infinite order. -/
example (r : Fin 1 → FreeGroup (Fin 2)) : ∃ i : Fin 2, ∀ k : ℕ,
    (PresentedGroup.of i : PresentedGroup (Set.range r)) ^ k = 1 → k = 0 := by
  obtain ⟨s, hs, hinj⟩ := deficiencyFreeSubgroup_holds 2 1 r (by omega)
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  refine ⟨i, fun k hk => ?_⟩
  have h : (FreeGroup.of (⟨i, hi⟩ : s)) ^ k = 1 := hinj (by simpa using hk)
  simpa using congrArg FreeGroup.toWord h

/-- A group with at least two more generators than relators contains a free group of rank two. -/
example {m n : ℕ} (r : Fin n → FreeGroup (Fin m)) (hnm : n + 2 ≤ m) :
    ∃ f : FreeGroup (Fin 2) →* PresentedGroup (Set.range r), Function.Injective f := by
  obtain ⟨s, hs, hinj⟩ := deficiencyFreeSubgroup_holds m n r (by omega)
  obtain ⟨e⟩ : Nonempty (Fin 2 ↪ s) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  exact ⟨(FreeGroup.lift fun i : s => PresentedGroup.of i.1).comp (FreeGroup.map e),
    hinj.comp (FreeGroup.map_injective e.injective)⟩

/-- The number of free generators is optimal: the only generator of `⟨x | x⟩` is trivial. -/
example : ¬ ∃ s : Finset (Fin 1), s.card = 1 ∧
    Function.Injective (FreeGroup.lift fun i : s => (PresentedGroup.of (i : Fin 1) :
      PresentedGroup (Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1))))) := by
  rintro ⟨s, hs, hinj⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  refine FreeGroup.of_ne_one (⟨i, hi⟩ : s) (hinj ?_)
  rw [map_one, FreeGroup.lift_apply_of]
  exact PresentedGroup.one_of_mem (Set.mem_range_self i)
