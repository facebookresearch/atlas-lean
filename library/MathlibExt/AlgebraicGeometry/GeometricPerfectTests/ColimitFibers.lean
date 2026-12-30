/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PointMap
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Degreewise colimits of a diagram of right DG modules

When the coefficient module category has colimits of the indexing shape, each object gives a colimit
cochain complex. Homogeneous arrows act on these complexes, compatibly with the colimit legs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGModuleColimits

universe u v w
variable {k : Type u} [CommRing k] {C : DGCat k} {J : Type v} [Category.{w} J]
    (D : J ⥤ RightModule k C) [HasColimitsOfShape J (ModuleCat.{u} k)]

/-- The diagram obtained by evaluation at an object and a cochain degree. -/
abbrev fiber (x : Cᵒᵖ) (i : ℤ) : J ⥤ ModuleCat.{u} k :=
  D ⋙ moduleEvaluationFunctor x ⋙ HomologicalComplex.eval _ _ i

/-- Differentials in the diagram of fibers form a natural transformation. -/
def differential (x : Cᵒᵖ) (i j : ℤ) : fiber D x i ⟶ fiber D x j where
  app t := ((D.obj t).toEnrichedFunctor.obj x).d i j
  naturality _ _ a := (moduleComponent (D.map a) x).comm i j

/-- The colimit complex at a test object. -/
def value (x : Cᵒᵖ) : Cochains k where
  X i := colimit (fiber D x i)
  d i j := colimMap (differential D x i j)
  shape i j h := colimit.hom_ext fun t ↦ by
    rw [ι_colimMap, Limits.comp_zero]
    change ((D.obj t).toEnrichedFunctor.obj x).d i j ≫ _ = 0
    rw [HomologicalComplex.shape _ _ _ h]
    exact Limits.zero_comp
  d_comp_d' i j m _ _ := colimit.hom_ext fun t ↦ by
    rw [ι_colimMap_assoc, ι_colimMap, ← Category.assoc, Limits.comp_zero]
    change (((D.obj t).toEnrichedFunctor.obj x).d i j ≫ ((D.obj t).toEnrichedFunctor.obj x).d j m) ≫
      _ = 0
    rw [HomologicalComplex.d_comp_d]
    exact Limits.zero_comp

/-- Insert a fiber into its degreewise colimit. -/
abbrev leg (t : J) (x : Cᵒᵖ) (i : ℤ) : ((D.obj t).toEnrichedFunctor.obj x).X i ⟶
    (value D x).X i := colimit.ι (fiber D x i) t

/-- Each insertion commutes with the colimit differential. -/
@[reassoc] theorem leg_d (t : J) (x : Cᵒᵖ) (i j : ℤ) :
    leg D t x i ≫ (value D x).d i j = ((D.obj t).toEnrichedFunctor.obj x).d i j ≫ leg D t x j :=
  ι_colimMap (differential D x i j) t

/-- Each homogeneous action in a fixed pair of degrees commutes with the diagram maps. -/
def arrow {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) (i j : ℤ) (h : i + p = j) :
    fiber D x i ⟶ fiber D y j where
  app t := ((D.obj t).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h
  naturality _ _ f := (moduleComponent_dgMap (D.map f) a i j h).symm

/-- The colimit action as a cochain on the degreewise colimits. -/
def onCochain {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) : Cochain (value D x) (value D y) p :=
  Cochain.mk fun i j h ↦ colimMap (arrow D a i j h)

/-- Each insertion intertwines the original action with the colimit action. -/
@[reassoc] theorem leg_action (t : J) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    (i j : ℤ) (h : i + p = j) : leg D t x i ≫ (onCochain D a).v i j h =
      ((D.obj t).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h ≫ leg D t y j :=
  ι_colimMap (arrow D a i j h) t

end MathlibExt.CategoryTheory.DGModuleColimits
