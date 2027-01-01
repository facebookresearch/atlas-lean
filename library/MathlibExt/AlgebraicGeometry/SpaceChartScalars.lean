/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
import Mathlib.CategoryTheory.Center.Linear

/-!
# Scalars on small étale module sheaves

For a source space over `Spec A`, morphisms of module sheaves are linear over the
lifted coefficient ring, with the prescribed scalar action on every chart.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u

variable {X : SourceSpace.{u}} {A : CommRingCat.{u}} (π : X.sheaf ⟶ represented.obj (Spec A))

private lemma chartScalarMap_naturality {U V : EtaleChart X} (f : U ⟶ V) (r : A) :
    (structurePresheaf X).map f.op (chartScalarMap A π V r) = chartScalarMap A π U r := by
  have h : f.schemeMap ≫ chartStructuralMap π V = chartStructuralMap π U := by
    apply represented.map_injective
    rw [Functor.map_comp, chartStructuralMap_normalized, chartStructuralMap_normalized,
      ← Category.assoc, f.commutes]
  change (Scheme.Γ.map (chartStructuralMap π V).op ≫ Scheme.Γ.map f.schemeMap.op)
    ((Scheme.ΓSpecIso A).inv r) = _
  rw [← Functor.map_comp, ← op_comp, h]
  rfl

private noncomputable def chartScalarCenter [SiteSource X] : A →+* CatCenter (Modules X) := by
  let ρ (U : (EtaleChart X)ᵒᵖ) : A →+* (structureRing X).obj.obj U :=
    chartScalarMap A π U.unop
  exact {
    toFun r := .of {
      app M := ⟨{
        app U := by
          letI : CommRing ((structureRing X).obj.obj U) :=
            inferInstanceAs (CommRing (Scheme.Γ.obj (op U.unop.scheme)))
          exact ModuleCat.ofHom
            (LinearMap.lsmul ((structureRing X).obj.obj U) (M.val.obj U) (ρ U r))
        naturality {U V} f := by
          ext s
          have h : (structureRing X).obj.map f (ρ U r) = ρ V r :=
            chartScalarMap_naturality π f.unop r
          change ρ V r • M.val.restrictₛₗ f s = M.val.restrictₛₗ f (ρ U r • s)
          rw [map_smulₛₗ, ← h]
      }⟩
      naturality _ _ a := by
        ext U s
        exact ((a.val.app U).hom.map_smul (ρ U r) s).symm }
    map_one' := by
      ext M U s
      change ρ U 1 • s = s
      rw [map_one, one_smul]
    map_mul' r t := by
      ext M U s
      change ρ U (r * t) • s = ρ U r • ρ U t • s
      rw [map_mul, mul_smul]
    map_zero' := by
      ext M U s
      change ρ U 0 • s = 0
      rw [map_zero, zero_smul]
    map_add' r t := by
      ext M U s
      change ρ U (r + t) • s = ρ U r • s + ρ U t • s
      rw [map_add, add_smul] }

/-- Source linearity is fixed by every actual Γ chart action, including its coefficient-ring unit. -/
public noncomputable def native_space_scalar_linearity (X : SourceSpace.{u}) [SiteSource X]
    (A : CommRingCat.{u}) (π : X.sheaf ⟶ represented.obj (Spec A)) : ScalarLinearitySource A π where
  linear := Linear.ofRingMorphism ((chartScalarCenter π).comp ULift.ringEquiv.toRingHom)
  normalized _ _ a r U s := (a.val.app (op U)).hom.map_smul (chartScalarMap A π U r.down) s
