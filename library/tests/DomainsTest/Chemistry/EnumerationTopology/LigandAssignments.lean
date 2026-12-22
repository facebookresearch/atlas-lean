/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.LigandAssignments
import Mathlib.GroupTheory.Perm.Basic

/-!
# Ligand assignment tests

On two sites with two ligand types, every permutation of the sites is an assignment with one
ligand of each type, the map taking only the first type is not one, the identity and the swap
give the same isomer under the full symmetric group, and that isomer is the same element of the
quotient.
-/

@[expose] public section

namespace DomainsTest.Chemistry.EnumerationTopology.LigandAssignments

open Domains.Chemistry.EnumerationTopology

private theorem perm_mem (σ : Equiv.Perm (Fin 2)) :
    (σ : Fin 2 → Fin 2) ∈ contentMaps (Fin 2) (Fin 2) (fun _ => 1) := by
  simp only [contentMaps, Set.mem_ofPred_eq]
  intro l
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨σ.symm l, σ.apply_symm_apply l⟩, fun y =>
    Subtype.ext (σ.injective (y.2.trans (σ.apply_symm_apply l).symm))⟩

/-- The identity places one ligand of each type. -/
example : (id : Fin 2 → Fin 2) ∈ contentMaps (Fin 2) (Fin 2) (fun _ => 1) :=
  perm_mem (Equiv.refl _)

/-- The constant map places no ligand of the second type. -/
example : (fun _ => 0 : Fin 2 → Fin 2) ∉ contentMaps (Fin 2) (Fin 2) (fun _ => 1) := by
  simp only [contentMaps, Set.mem_ofPred_eq, not_forall]
  refine ⟨1, ?_⟩
  have : IsEmpty {x : Fin 2 // (0 : Fin 2) = 1} := ⟨fun x => absurd x.2 (by decide)⟩
  rw [Nat.card_of_isEmpty]
  decide

/-- The swap gives the same isomer as the identity under the full symmetric group. -/
example : IsSameIsomer (Equiv.Perm (Fin 2)) (id : Fin 2 → Fin 2) (Equiv.swap 0 1) :=
  ⟨Equiv.swap 0 1, fun x => by simp [Equiv.Perm.smul_def]⟩

/-- The identity and the swap are one isomer. -/
example : (Quot.mk _ ⟨_, perm_mem (Equiv.refl _)⟩ :
      Isomers (Equiv.Perm (Fin 2)) (Fin 2) (Fin 2) (fun _ => 1)) =
    Quot.mk _ ⟨_, perm_mem (Equiv.swap 0 1)⟩ :=
  Quot.sound ⟨Equiv.swap 0 1, fun x => by simp [Equiv.Perm.smul_def]⟩

end DomainsTest.Chemistry.EnumerationTopology.LigandAssignments
