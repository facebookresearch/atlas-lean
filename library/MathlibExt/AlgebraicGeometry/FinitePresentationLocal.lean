/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/AlgebraicGeometry/Modules/Tilde.lean` (Mathlib):
Copyright (c) 2024 Weihong Xu. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Kevin Buzzard, Johan Commelin, Amelia Livingston, Sophie Morel, Jujian Zhang, Weihong Xu,
  Andrew Yang, Brian Nugent
The adapted portion is `exists_isOpenCover_isFinite_presentation`: its statement and proof follow
`AlgebraicGeometry.Scheme.Modules.exists_isOpenCover_presentation`, with finite presentations.
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely presented sheaves of modules, locally on a scheme

A sheaf of modules on a scheme is finitely presented if and only if it has finite presentations on
the members of an open cover, which can be taken affine.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry

/-- Let `R` be a Noetherian ring and `M` a finitely generated `R`-module. The sheaf of modules on
`Spec R` associated to `M` has a finite presentation. -/
theorem exists_isFinite_presentation_tilde {R : CommRingCat.{u}} [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ σ : (tilde M).Presentation, σ.IsFinite := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  let S : Set M := s
  have hS : Finite S := s.finite_toSet
  have : IsNoetherian R (↥S →₀ R) := inferInstance
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian
    (LinearMap.ker (Finsupp.linearCombination R ((↑) : S → M)))
  let T : Set (↥S →₀ R) := t
  have hT : Finite T := t.finite_toSet
  let σ := presentationTilde.{u} M S hs T ht
  exact ⟨σ, { isFiniteType_generators := ⟨hS⟩, isFiniteType_relations := ⟨hT⟩ }⟩

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- The restriction of a finite presentation of a sheaf of modules along an open immersion is
finite. -/
instance isFinite_presentationRestrict {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {M : X.Modules} (σ : M.Presentation) [h : σ.IsFinite] :
    (presentationRestrict f σ).IsFinite where
  isFiniteType_generators := ⟨h.isFiniteType_generators.finite⟩
  isFiniteType_relations := ⟨h.isFiniteType_relations.finite⟩

/-- A sheaf of modules on a scheme is finitely presented if its restrictions to the members of an
open cover have finite presentations. -/
theorem isFinitePresentation_of_isOpenCover (M : X.Modules) {ι : Type u} (U : ι → X.Opens)
    (hU : IsOpenCover U) (σ : ∀ i, (M.restrict (U i).ι).Presentation) (hσ : ∀ i, (σ i).IsFinite) :
    SheafOfModules.IsFinitePresentation.{u} M := by
  have P (i : ι) : ∃ τ : (SheafOfModules.over M (U i)).Presentation, τ.IsFinite := by
    let e := overEquiv (U i)
    let I : SheafOfModules.{u} (U i : Scheme.{u}).ringCatSheaf ⥤
      SheafOfModules.{u} (X.ringCatSheaf.over (U i)) := e.inverse
    have : I.IsLeftAdjoint := (e.symm.toAdjunction).isLeftAdjoint
    have : PreservesColimitsOfSize.{u, u} I := inferInstance
    let τ : (I.obj (M.restrict (U i).ι)).Presentation := (σ i).map I (e.unitIso.app _)
    let θ : I.obj (M.restrict (U i).ι) ≅ SheafOfModules.over M (U i) :=
      I.mapIso ((overFunctorEquiv (U i)).app M).symm ≪≫ (e.unitIso.app _).symm
    exact ⟨τ.ofIsIso θ.hom,
      { isFiniteType_generators := ⟨((hσ i).isFiniteType_generators).finite⟩
        isFiniteType_relations := ⟨((hσ i).isFiniteType_relations).finite⟩ }⟩
  choose P hP using P
  have hc : (Opens.grothendieckTopology X).CoversTop U := (Opens.coversTop_iff _ _).mpr hU
  let D : SheafOfModules.QuasicoherentData.{u, u} M :=
    { I := ι, X := U, coversTop := hc, presentation := P }
  have hD : D.IsFinitePresentation := by
    constructor
    intro i
    exact hP i
  exact SheafOfModules.IsFinitePresentation.mk.{u} (M := M) ⟨D, hD⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented sheaf of modules on a scheme has finite presentations on the members of an
open cover by affine open subsets. -/
theorem exists_isOpenCover_isFinite_presentation (M : X.Modules)
    (h : SheafOfModules.IsFinitePresentation.{u} M) :
    ∃ (ι : Type u) (U : ι → X.Opens) (σ : ∀ i, (M.restrict (U i).ι).Presentation),
      IsOpenCover U ∧ (∀ i, IsAffineOpen (U i)) ∧ ∀ i, (σ i).IsFinite := by
  obtain ⟨D, hD⟩ := h
  choose κ hsub heq using fun i ↦ Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (D.X i)
  have key (j : Σ i : D.I, κ i) :
      ∃ σ : (M.restrict (Scheme.Opens.ι j.2.1)).Presentation, σ.IsFinite := by
    let v := X.homOfLE (U := j.2) (V := D.X j.1) (by rw [heq]; exact le_sSup j.2.2)
    have : PreservesColimitsOfSize.{u, u} (restrictFunctor v) := inferInstance
    let F := (overEquiv (D.X j.1)).functor ⋙ restrictFunctor v
    let iso : SheafOfModules.overFunctor X.ringCatSheaf _ ⋙ F ≅ restrictFunctor
      (Scheme.Opens.ι j.2.1) := (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
        (restrictFunctorComp _ _).symm ≪≫ (restrictFunctorCongr (by simp [v]))
    have hP := hD.isFinite_presentation j.1
    exact ⟨SheafOfModules.Presentation.ofIsIso.{u, u, u} (iso.app M).hom <|
        (D.presentation j.1).map F (Scheme.Modules.restrictUnitIso _).symm,
      { isFiniteType_generators := ⟨hP.isFiniteType_generators.finite⟩
        isFiniteType_relations := ⟨hP.isFiniteType_relations.finite⟩ }⟩
  choose σ hσ using key
  refine ⟨Σ i : D.I, κ i, fun j => j.2, σ, ?_, fun j => hsub _ j.2.2, hσ⟩
  have cov := D.coversTop
  rw [Opens.coversTop_iff, IsOpenCover] at cov
  rw [IsOpenCover, iSup_sigma, ← cov]
  refine iSup_congr fun i ↦ ?_
  rw [heq i, sSup_eq_iSup']

end Scheme.Modules

end AlgebraicGeometry
