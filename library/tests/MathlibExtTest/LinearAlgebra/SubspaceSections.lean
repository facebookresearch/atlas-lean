/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SubspaceSections

open Submodule.Section

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

private def twoSteps (A : Submodule k M) : Bool → Submodule.Section k M
  | false => ⟨(⊥, A), bot_le⟩
  | true => ⟨(A, ⊤), le_top⟩

private theorem twoSteps_separated (A : Submodule k M) : Separated (twoSteps A) := by
  rintro (_ | _) (_ | _) h <;> simp_all [twoSteps]

private theorem twoSteps_cover (A : Submodule k M) : Covers (twoSteps A) := by
  intro X hX
  by_cases h : A ≤ X
  · exact ⟨true, by simpa [twoSteps, sup_eq_left.mpr h] using hX⟩
  · exact ⟨false, by simpa [twoSteps, eq_comm] using h⟩

-- A two-step flag gives the internal sum of the first subspace and a complement.
example (A B : Submodule k M) (h : IsCompl A B) :
    DirectSum.IsInternal (fun i : Bool ↦ if i then B else A) := by
  apply isInternal_of_separated_covers (twoSteps A) (twoSteps_separated A) (twoSteps_cover A)
  · rintro (_ | _) <;> simp [twoSteps, h.disjoint.symm]
  · rintro (_ | _) <;> simp [twoSteps, sup_comm, h.sup_eq_top]

-- Refining by the single section (0,M) leaves a disjoint covering family disjoint and covering.
example {ι : Type*} (F : ι → Submodule.Section k M) (hd : Separated F) (hc : Covers F) :
    let g : Unit → Submodule.Section k M := fun _ ↦ ⟨(⊥, ⊤), bot_le⟩
    let H := fun p : ι × Unit ↦ (F p.1).refineBy (g p.2)
    Separated H ∧ Covers H := by
  let g : Unit → Submodule.Section k M := fun _ ↦ ⟨(⊥, ⊤), bot_le⟩
  refine separated_covers_refinement F g hd hc ?_ ?_
  · intro a b hab
    exact (hab (Subsingleton.elim ..)).elim
  · intro Y Z hZY
    refine ⟨(), ?_⟩
    simpa [g, eq_comm] using hZY
