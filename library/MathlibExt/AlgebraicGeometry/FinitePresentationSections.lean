/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineModuleExactness

import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Finite generation of sections over small affine opens

A finitely presented module on a scheme has, near every point, an open neighbourhood such that its
restriction along any open immersion into that neighbourhood is a quotient of a free module of
finite rank. When the source of the open immersion is the spectrum of a ring, the global sections of
the restriction form a finitely generated module.
-/

public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.FinitePresentationSections

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false in
/-- Near every point, a finitely presented module restricts to a quotient of a free module of finite
rank along every open immersion with image in a suitable neighbourhood. -/
theorem exists_epi_free {X : Scheme.{u}} (F : X.Modules)
    [SheafOfModules.IsFinitePresentation.{u} F]
    (x : X) : ∃ U : X.Opens, x ∈ U ∧ ∀ {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f],
      f.opensRange ≤ U → ∃ (I : Type u) (_ : Finite I)
        (φ : (SheafOfModules.free.{u} I : Y.Modules) ⟶ F.restrict f), Epi φ := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData (M := F)
  have hcov := q.coversTop
  rw [Opens.coversTop_iff, IsOpenCover] at hcov
  obtain ⟨i, hx⟩ := Opens.mem_iSup.1 (hcov.ge (Opens.mem_top x))
  let U : X.Opens := q.X i
  refine ⟨U, hx, fun {Y} f _ hf ↦ ?_⟩
  -- Factor the open immersion through the open subset, and transport the local presentation.
  let v : Y ⟶ (U : Scheme.{u}) := IsOpenImmersion.lift U.ι f (by
    have h : (f.opensRange : Set X) ⊆ U := hf
    simpa using h)
  have hv : v ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (v ≫ U.ι) := by rwa [hv]
  have : IsOpenImmersion v := IsOpenImmersion.of_comp v U.ι
  have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor v) := inferInstance
  let H := (Scheme.Modules.overEquiv U).functor ⋙ Scheme.Modules.restrictFunctor v
  let e : SheafOfModules.overFunctor X.ringCatSheaf _ ⋙ H ≅ Scheme.Modules.restrictFunctor f :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
      (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫ Scheme.Modules.restrictFunctorCongr hv
  have hH : PreservesColimitsOfSize.{u, u} H := by
    have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv U).functor := inferInstance
    exact comp_preservesColimits _ _
  let P := (q.presentation i).map H (Scheme.Modules.restrictUnitIso _).symm
  have hP : Finite P.generators.I := by
    have h : P.generators.I = (q.presentation i).generators.I :=
      SheafOfModules.Presentation.map_generators_I _ _ _
    rw [h]
    exact (hq.isFinite_presentation i).isFiniteType_generators.finite
  have hπ : Epi P.generators.π := P.generators.epi
  have he : Epi (e.app F).hom := @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (e.app F))
  exact ⟨P.generators.I, hP, P.generators.π ≫ (e.app F).hom, @epi_comp _ _ _ _ _ _ hπ _ he⟩

/-- The restriction of a finitely presented module along an open immersion is quasi-coherent. -/
theorem isQuasicoherent_restrict {X Y : Scheme.{u}} (F : X.Modules)
    [SheafOfModules.IsFinitePresentation.{u} F] (f : Y ⟶ X) [IsOpenImmersion f] :
    (F.restrict f).IsQuasicoherent := by
  obtain ⟨q, -⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData (M := F)
  have : F.IsQuasicoherent := q.isQuasicoherent
  exact Scheme.Modules.isQuasicoherent_restrictFunctor f F

/-- The restriction of a finitely presented module along an open immersion from the spectrum of a
ring is the quasi-coherent module associated with its global sections. -/
theorem isIso_fromTildeΓ_restrict {X : Scheme.{u}} {R : CommRingCat.{u}} (F : X.Modules)
    [SheafOfModules.IsFinitePresentation.{u} F] (f : Spec R ⟶ X) [IsOpenImmersion f] :
    IsIso (F.restrict f).fromTildeΓ :=
  have := isQuasicoherent_restrict F f
  Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _

/-- The global sections of a quasi-coherent quotient of a free module of finite rank on the spectrum
of a ring form a finitely generated module. -/
theorem finite_moduleSpecΓ {R : CommRingCat.{u}} (F : (Spec R).Modules) [F.IsQuasicoherent]
    {I : Type u} [Finite I] (φ : (SheafOfModules.free.{u} I : (Spec R).Modules) ⟶ F) [Epi φ] :
    Module.Finite R (moduleSpecΓFunctor.obj F) := by
  let N : ModuleCat.{u} R := ModuleCat.of R (I →₀ R)
  let ψ : tilde N ⟶ F := (tildeFinsupp I).hom ≫ φ
  have hψ : Epi ψ := @epi_comp _ _ _ _ _ _
    (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (tildeFinsupp I))) φ ‹Epi φ›
  have h : Function.Surjective (ψ.app ⊤) :=
    AffineModuleExactness.app_surjective_of_epi ψ (isAffineOpen_top _)
  let e : N ≅ moduleSpecΓFunctor.obj (tilde N) := tilde.toTildeΓNatIso.app N
  let α : N ⟶ moduleSpecΓFunctor.obj F := e.hom ≫ moduleSpecΓFunctor.map ψ
  have hα : Function.Surjective α := by
    have h₁ : Function.Surjective e.hom := e.toLinearEquiv.surjective
    have h₂ : Function.Surjective (moduleSpecΓFunctor.map ψ) := h
    exact h₂.comp h₁
  have : Module.Finite R N := inferInstanceAs (Module.Finite R (I →₀ R))
  exact Module.Finite.of_surjective α.hom hα

end MathlibExt.AlgebraicGeometry.FinitePresentationSections
