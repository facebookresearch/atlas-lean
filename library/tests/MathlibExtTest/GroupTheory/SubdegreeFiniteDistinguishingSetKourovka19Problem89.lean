/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Distinguishing the left translations of a countably infinite group
-/

open MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89Wanted

example (Γ : Type) [Group Γ] [Countable Γ] [Infinite Γ] :
    ∃ X : Set Γ, ∀ g : Γ, (fun x => g * x) '' X = X → g = 1 := by
  let L := MulAction.toPermHom Γ Γ
  have hclosed : @IsClosed _ Equiv.Perm.pointwiseTopology (L.range : Set (Equiv.Perm Γ)) := by
    let _ : TopologicalSpace Γ := ⊥
    let _ : DiscreteTopology Γ := ⟨rfl⟩
    let _ : TopologicalSpace (Equiv.Perm Γ) := Equiv.Perm.pointwiseTopology
    have h (x : Γ) : Continuous (fun f : Equiv.Perm Γ => f x) :=
      (continuous_apply x).comp (continuous_induced_dom (f := fun f : Equiv.Perm Γ => ⇑f))
    have eq : (L.range : Set (Equiv.Perm Γ)) = ⋂ x : Γ, {f | f x = f 1 * x} := by
      ext f
      rw [Set.mem_iInter]
      constructor
      · rintro ⟨g, rfl⟩ x
        change g * x = g * 1 * x
        rw [mul_one]
      exact fun hf => ⟨f 1, Equiv.ext fun x => (hf x).symm⟩
    rw [eq]
    exact isClosed_iInter fun x => isClosed_eq (h x)
      ((continuous_of_discreteTopology (f := fun y => y * x)).comp (h 1))
  have hsub (a b : Γ) :
      {c : Γ | ∃ g ∈ L.range, g a = a ∧ g b = c}.Finite := by
    apply (Set.finite_singleton b).subset
    rintro _ ⟨_, ⟨g, rfl⟩, ha, rfl⟩
    change g * a = a at ha
    change g * b = b
    rw [mul_right_cancel (ha.trans (one_mul a).symm), one_mul]
  have hm : ∀ g ∈ L.range, g ≠ 1 → {x : Γ | g x ≠ x}.Infinite := by
    rintro _ ⟨g, rfl⟩ hg
    apply Set.infinite_univ.mono
    intro x _ he
    change g * x = x at he
    exact hg (by rw [mul_right_cancel (he.trans (one_mul x).symm), map_one])
  obtain ⟨X, hX⟩ := closedSubdegreeFiniteDistinguishingSet_holds Γ L.range hclosed hsub hm
  refine ⟨X, fun g hg => ?_⟩
  have h := DFunLike.congr_fun (hX (L g) ⟨g, rfl⟩ hg) 1
  change g * 1 = 1 at h
  simpa using h
