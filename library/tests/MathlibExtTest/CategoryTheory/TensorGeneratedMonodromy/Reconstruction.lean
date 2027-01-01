/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.TensorGeneratedMonodromy.Reconstruction

open MathlibExt.CategoryTheory.TensorGeneratedMonodromy
open WantedExt.CategoryTheory.TensorGeneratedMonodromy

universe u v

variable (k : Type u) [Field k] (Γ : Type v) [Group Γ] (r : ℕ)
  (ρ : Γ →* Matrix.GeneralLinearGroup (Fin r) k) (S : Type u) [CommRing S] [Algebra k S]

-- The specified image of each group element has a unique lift after extending coefficients.
example (γ : Γ) : ∃! η : TensorAutomorphisms k Γ r ρ S,
    generatorMatrix k Γ r ρ S η = Matrix.GeneralLinearGroup.map (algebraMap k S) (ρ γ) := by
  obtain ⟨hinj, himg⟩ := tensorAutomorphism_generator_image k Γ r ρ S
  obtain ⟨η, hη⟩ := (himg _).2 (isMonodromyPoint_image k Γ r ρ S γ)
  exact ⟨η, hη, fun θ hθ ↦ hinj (hθ.trans hη.symm)⟩

-- For a zero-dimensional generator, even the automorphisms on the other objects are forced.
example (ρ₀ : Γ →* Matrix.GeneralLinearGroup (Fin 0) k) :
    Subsingleton (TensorAutomorphisms k Γ 0 ρ₀ S) := by
  refine ⟨fun η θ ↦ (tensorAutomorphism_generator_image k Γ 0 ρ₀ S).1 ?_⟩
  exact Subsingleton.elim _ _
