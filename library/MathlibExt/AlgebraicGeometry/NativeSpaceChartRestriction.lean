/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleChartAdjunction
public import MathlibExt.AlgebraicGeometry.EtaleChartTopology
public import MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations

/-!
# Restriction of modules to an étale chart

Given `EtaleStructureSource S` for every scheme `S` and `SiteSource X` for the chosen space `X`,
restriction to an étale chart evaluates a module sheaf on the same test scheme, viewed over `X`.
It preserves finite limits because they are computed on underlying presheaves, and colimits
because restriction is a left adjoint.

## References

* [The Stacks project authors, *The Stacks Project*
  (Tag 03G8)][stacks-project] (not read; unverified).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations

universe u

private theorem pushforwardPreservesFiniteLimits {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
    {R : Sheaf K RingCat.{u}} {S : Sheaf J RingCat.{u}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R) :
    PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ) := by
  let V := SheafOfModules.forget.{u} S ⋙ PresheafOfModules.toPresheaf _
  have h : PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ ⋙ V) :=
    inferInstanceAs (PreservesFiniteLimits ((SheafOfModules.forget.{u} R ⋙
      PresheafOfModules.toPresheaf R.obj) ⋙ (Functor.whiskeringLeft _ _ _).obj F.op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ V

/-- Construct the actual source chart inclusion and exact Γ-module restriction. -/
@[nolint defsWithUnderscore]
def native_space_chart_restriction (O : ∀ S : Scheme.{u}, EtaleStructureSource S)
    (X : SourceSpace.{u}) [SiteSource X] (U : EtaleChart X) : ChartRestrictionSource O U := by
  let e : etaleStructureRing O U.scheme ≅ (U.reindex.sheafPushforwardContinuous RingCat
      U.scheme.smallEtaleTopology (smallEtaleTopology X)).obj (structureRing X) := Iso.refl _
  exact {
    reindex := U.reindex
    scheme_eq := fun _ ↦ rfl
    object_map := fun _ ↦ HEq.rfl
    map_eq := fun _ _ _ ↦ HEq.rfl
    ringMap := e.hom
    ringMap_eq := fun Z ↦ by
      change 𝟙 _ = (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 (op Z.left)))
      rw [Scheme.Γ.map_id]
      exact ((forget₂ CommRingCat RingCat).map_id _).symm
    finiteLimits := pushforwardPreservesFiniteLimits e.hom
    finiteColimits := inferInstance }
