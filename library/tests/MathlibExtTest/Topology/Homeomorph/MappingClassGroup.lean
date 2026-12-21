/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homeomorph.MappingClassGroup

open Homeomorph

variable {X : Type*} [TopologicalSpace X]

-- A homeomorphism may permute marked points, but a boundary point may not move.
example (G : Subgroup (X ≃ₜ X)) (f : X ≃ₜ X) (hf : f ∈ G) (x : X)
    (h : f x ≠ x) (h₂ : f (f x) = x) :
    f ∈ relativeSubgroup G ∅ {x, f x} ∧ f ∉ relativeSubgroup G {x} ∅ := by
  constructor
  · refine ⟨hf, by simp, fun y ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hy | hy)
      · exact Or.inr (f.injective (hy.trans h₂.symm))
      · exact Or.inl (f.injective hy)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl h₂
  · rintro ⟨_, hfix, _⟩
    exact h (hfix x (Set.mem_singleton x))

-- Equality in the actual quotient recovers an isotopy in the constrained subgroup.
example (G : Subgroup (X ≃ₜ X)) (B P : Set X) (f g : relativeSubgroup G B P)
    (h : (f : mappingClassGroup G B P) = (g : mappingClassGroup G B P)) :
    Nonempty (IsotopyIn (relativeSubgroup G B P) f g) :=
  (quotient_identityIsotopySubgroup_mk_eq_iff (relativeSubgroup G B P) f g).mp h
