/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.Matroid.Constructions
import MathlibExt.Combinatorics.Matroid.MatroidUnion

open Matroid Set

private def choose (b : Bool) : Matroid Bool := uniqueBaseOn {b} univ

private lemma choose_indep_iff (b : Bool) (X : Set Bool) : (choose b).Indep X ↔ X ⊆ {b} :=
  uniqueBaseOn_indep_iff (subset_univ _)

-- Each component on the two-point ground allows only its own singleton. The union allows both
-- points together, whereas their intersection does not even allow a singleton.
example : (finiteUnion choose).Indep univ ∧ ∀ b, ¬ (choose b).Indep univ := by
  constructor
  · refine (finiteUnion_indep_iff choose).mpr
      ⟨fun b ↦ {b}, fun b ↦ (choose_indep_iff b _).2 Subset.rfl, ?_⟩
    ext b
    simp
  · intro b h
    have hmem := (choose_indep_iff b _).mp h (mem_univ (!b))
    cases b <;> simp at hmem

-- The witnesses may overlap: both matroids contribute the same singleton.
example : (finiteUnion (fun _ : Bool ↦ choose false)).Indep ({false} : Set Bool) := by
  exact (finiteUnion_indep_iff (fun _ : Bool ↦ choose false)).mpr
    ⟨fun _ ↦ {false}, fun _ ↦ (choose_indep_iff false _).2 Subset.rfl, by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun hx ↦ ⟨false, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩⟩

-- Repeating the matroid does not remove its common loop from the ground or make it independent.
example : (finiteUnion (fun _ : Bool ↦ choose false)).E = univ ∧
    ¬ (finiteUnion (fun _ : Bool ↦ choose false)).Indep ({true} : Set Bool) := by
  refine ⟨?_, ?_⟩
  · simp only [finiteUnion_ground, choose, uniqueBaseOn_ground]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨false, hx⟩⟩
  · intro h
    obtain ⟨I, hI, hEq⟩ := (finiteUnion_indep_iff (fun _ : Bool ↦ choose false)).mp h
    have hmem : true ∈ ⋃ i, I i := by rw [← hEq]; simp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    have ht := (choose_indep_iff false _).mp (hI i) hi
    simp at ht

-- Only elements on some constituent ground belong to the union's ground.
example : (finiteUnion (fun _ : Bool ↦ loopyOn ({false} : Set Bool))).E = {false} := by
  simp

-- The empty union has empty ground even on a nonempty ambient type.
example (M : Fin 0 → Matroid Bool) : finiteUnion M = emptyOn Bool := by
  rw [← ground_eq_empty_iff]
  simp
