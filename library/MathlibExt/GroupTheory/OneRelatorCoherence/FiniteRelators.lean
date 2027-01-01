/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.RelationModule
public import MathlibExt.GroupTheory.OneRelatorCoherence.Augmentation

/-!
# Finite generation of the relation module
-/

@[expose] public section

universe u v

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.RelationModule

open MonoidAlgebra
open MathlibExt.GroupTheory.FoxCalculus renaming deriv → fox

section FiniteRelators

variable {K : Type u} [Field K] {X : Type} [DecidableEq X] [Finite X]
  {G : Type} [Group G] (π : FreeGroup X →* G)

-- On a finite generating alphabet, if the augmentation ideal is finitely presented, finitely
-- many relators suffice to span the derivative vectors of all relations.
theorem exists_finite_relators (hπ : Function.Surjective π)
    (hfp : Module.FinitePresentation (MonoidAlgebra K G) (augIdeal K G)) :
    ∃ T : Finset (FreeGroup X), (∀ t ∈ T, t ∈ π.ker) ∧ ∀ r ∈ π.ker, (fun s => fox K π s r) ∈
      Submodule.span (MonoidAlgebra K G) ((fun t s => fox K π s t) '' (T : Set (FreeGroup X))) := by
  classical
  have := Fintype.ofFinite X
  let P₀ : (X → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] MonoidAlgebra K G :=
    Fintype.linearCombination _ (fun x => single (π (FreeGroup.of x)) (1 : K) - 1)
  have hP₀ : ∀ a, P₀ a = ∑ x, a x * (single (π (FreeGroup.of x)) (1 : K) - 1) := fun a => by
    simp [P₀, Fintype.linearCombination_apply, smul_eq_mul]
  have hmem : ∀ a, P₀ a ∈ augIdeal K G := by
    intro a
    apply (mem_augIdeal _).mpr
    rw [hP₀, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp
  let P : (X → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] augIdeal K G :=
    P₀.codRestrict _ hmem
  have hP : Function.Surjective P := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ := exists_eq_sum_of_mem_augIdeal (K := K) π hπ y hy
    exact ⟨a, Subtype.ext ((hP₀ a).trans ha.symm)⟩
  have hker : LinearMap.ker P =
      Submodule.span (MonoidAlgebra K G) ((fun t s => fox K π s t) '' (π.ker : Set _)) := by
    let B := Group.Presentation.ofFreeGroupHom π hπ ↑π.ker
      (by rw [Subgroup.normalClosure_eq_self])
    have he := (FoxCalculus.presentation_exact B K).1
    rw [LinearMap.exact_iff, Finsupp.range_linearCombination,
      show B.lift = π by simp [B, Group.Generators.ofFreeGroupHom_lift]] at he
    rw [show LinearMap.ker P = LinearMap.ker P₀ from LinearMap.ker_codRestrict _ _ _,
      Set.image_eq_range]
    exact he
  have hfg : (LinearMap.ker P).FG := Module.FinitePresentation.fg_ker P hP
  rw [hker, Submodule.fg_span_iff_fg_span_finset_subset] at hfg
  obtain ⟨s', hs', hspan⟩ := hfg
  obtain ⟨T, hT, rfl⟩ := Finset.subset_set_image_iff.mp hs'
  refine ⟨T, fun t ht => hT ht, fun r hr => ?_⟩
  rw [← Finset.coe_image, ← hspan]
  exact Submodule.subset_span ⟨r, hr, rfl⟩

end FiniteRelators

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.RelationModule
