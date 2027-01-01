/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import MathlibExt.CategoryTheory.Abelian.RightDerived.DegreeOne
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Topology.Sheaves.Flasque

/-!
# Sections of short exact sequences of sheaves of modules, and flasque sheaves

For a short exact sequence `M₁ ⟶ M₂ ⟶ M₃` of sheaves of modules on a scheme, a section of `M₂` with
zero image in `M₃` comes from a section of `M₁`. For a scheme over a field `k`, the first right
derived functor of global sections, as a functor to `k`-modules, vanishes on flasque sheaves of
modules, those whose restriction maps are all surjective.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_app_eq_of_shortExact`
* `AlgebraicGeometry.Scheme.Modules.isZero_rightDerived_one_of_flasque`
-/

@[expose] public section

open CategoryTheory Limits
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (sectionsFunctor)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The short complex of abelian sheaves underlying a short exact sequence of sheaves of modules is
exact on the left. -/
private theorem exact_mono_toSheaf {S : ShortComplex (SheafOfModules.{u} X.ringCatSheaf)}
    (hS : S.ShortExact) :
    (S.map (SheafOfModules.toSheaf.{u} X.ringCatSheaf)).Exact ∧
      Mono (S.map (SheafOfModules.toSheaf.{u} X.ringCatSheaf)).f := by
  have := hS.mono_f
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  exact ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ hS.fIsKernel F),
    inferInstanceAs (Mono (F.map S.f))⟩

/-- In a short exact sequence `M₁ ⟶ M₂ ⟶ M₃` of sheaves of modules on a scheme, a section of `M₂`
over an open set whose image in `M₃` is zero is the image of a section of `M₁`. -/
theorem exists_app_eq_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (U : X.Opens) (s : Γ(S.X₂, U)) (hs : S.g.app U s = 0) :
    ∃ t : Γ(S.X₁, U), S.f.app U t = s := by
  let S' : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) :=
    ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) S.f S.g S.zero
  obtain ⟨hexact, hmono⟩ := exact_mono_toSheaf (S := S') hS
  exact TopCat.Sheaf.sections_exact_of_left_exact hexact hmono s hs

/-- In a short exact sequence `M₁ ⟶ M₂ ⟶ M₃` of sheaves of modules on a scheme with `M₁` flasque,
the map from the sections of `M₂` to the sections of `M₃` is surjective over every open set. -/
private theorem surjective_app_of_shortExact_of_flasque {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (hF : ∀ ⦃U V : X.Opens⦄ (h : U ≤ V), Function.Surjective (S.X₁.presheaf.map (homOfLE h).op))
    (U : X.Opens) : Function.Surjective (S.g.app U) := by
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let S' : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) :=
    ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) S.f S.g S.zero
  have hS' : S'.ShortExact := hS
  have := hS'.epi_g
  have hT : (S'.map F).ShortExact :=
    { exact := (exact_mono_toSheaf hS').1
      mono_f := (exact_mono_toSheaf hS').2
      epi_g := SheafOfModules.epi_toSheaf_map_of_epi S'.g }
  have : TopCat.Sheaf.IsFlasque (S'.map F).X₁ := ⟨fun i ↦ by
    rw [AddCommGrpCat.epi_iff_surjective]
    exact hF i.unop.le⟩
  exact (AddCommGrpCat.epi_iff_surjective _).mp
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) hT)

/-- Let `X` be a scheme over a field `k` and `M` a sheaf of modules on `X` all of whose restriction
maps are surjective. Then the first right derived functor of the global sections functor to
`k`-modules vanishes on `M`. -/
theorem isZero_rightDerived_one_of_flasque {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (M : X.Modules)
    (hF : ∀ ⦃U V : X.Opens⦄ (h : U ≤ V), Function.Surjective (M.presheaf.map (homOfLE h).op)) :
    IsZero (((sectionsFunctor f).rightDerived 1).obj M) := by
  let G := sectionsFunctor f
  let S : ShortComplex X.Modules := ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M))
    (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  obtain ⟨d, w₁, w₂, -, h₂⟩ := G.exists_connecting_rightDerived S hS
  have hd : Epi d := h₂.epi_f
    ((G.isZero_rightDerived_obj_injective_succ 0 (Injective.under M)).eq_zero_of_tgt _)
  have hg : Epi (G.map S.g) := by
    rw [ModuleCat.epi_iff_surjective]
    exact surjective_app_of_shortExact_of_flasque hS hF ⊤
  have hg' : Epi ((G.rightDerived 0).map S.g) := by
    have h : (G.rightDerived 0).map S.g = G.rightDerivedZeroIsoSelf.hom.app S.X₂ ≫ G.map S.g ≫
        G.rightDerivedZeroIsoSelf.inv.app S.X₃ := by simp
    rw [h]
    infer_instance
  exact IsZero.of_epi_eq_zero d (by
    rw [← cancel_epi ((G.rightDerived 0).map S.g), w₁, comp_zero])

end AlgebraicGeometry.Scheme.Modules
