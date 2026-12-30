/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PointMap
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ConeSquare

/-! # Cone maps of strict squares of right DG modules -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u
variable {k : Type u} [CommRing k] {C : DGCat k}
    {A B A' B' : RightModule k C} (f : A ⟶ B) (g : A' ⟶ B')
    (u : A ⟶ A') (v : B ⟶ B') (h : f ≫ v = u ≫ g)

/-- The chain map induced by the evaluated commutative square. -/
@[expose] def conePoint (hc : f ≫ v = u ≫ g) (x : Cᵒᵖ) :
    mappingCone (moduleComponent f x) ⟶ mappingCone (moduleComponent g x) :=
  mappingCone.map _ _ (moduleComponent u x) (moduleComponent v x) (by
    rw [← moduleComponent_comp, ← moduleComponent_comp, hc])

/-- The component map is Mathlib's cone map with the specified evaluations. -/
theorem conePoint_eq (x : Cᵒᵖ) (hc : moduleComponent f x ≫ moduleComponent v x =
    moduleComponent u x ≫ moduleComponent g x) :
    conePoint f g u v h x = mappingCone.map (moduleComponent f x) (moduleComponent g x)
      (moduleComponent u x) (moduleComponent v x) hc := rfl

/-- The shifted source inclusion intertwines the cone action with its shift sign. -/
@[reassoc] theorem inl_action {x y : Cᵒᵖ} (p i j : ℤ) (hij : i + p = j)
    (a : DGHom k p x y) :
    (mappingCone.inl (moduleComponent f x)).v (i + 1) i (by omega) ≫ coneAction f x y p i j hij a =
      p.negOnePow • ((A.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (i + 1) (j + 1) (by omega) ≫
        (mappingCone.inl (moduleComponent f y)).v (j + 1) j (by omega)) := by
  simp [coneAction, Preadditive.comp_add, Linear.comp_units_smul]

/-- The target inclusion of the cone intertwines the unshifted action. -/
@[reassoc] theorem inr_action {x y : Cᵒᵖ} (p i j : ℤ) (hij : i + p = j)
    (a : DGHom k p x y) :
    (mappingCone.inr (moduleComponent f x)).f i ≫ coneAction f x y p i j hij a =
      (B.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j hij ≫
        (mappingCone.inr (moduleComponent f y)).f j := by
  simp [coneAction, Preadditive.comp_add, Linear.comp_units_smul]

private theorem cone_compatible :
    MapCompatible (coneModule f) (coneModule g) (conePoint f g u v h) := by
  intro x y p a i j hij
  rw [coneModule_dgMap_v, coneModule_dgMap_v]
  change coneAction f x y p i j hij a ≫ (conePoint f g u v h y).f j =
    (conePoint f g u v h x).f i ≫ coneAction g x y p i j hij a
  unfold conePoint
  apply mappingCone.ext_from (moduleComponent f x) (i + 1) i rfl
  · rw [inl_action_assoc, mappingCone.inl_map_f_assoc, inl_action, Linear.comp_units_smul,
      Linear.units_smul_comp, Category.assoc, mappingCone.inl_map_f, moduleComponent_dgMap_assoc]
  · rw [inr_action_assoc, mappingCone.inr_map_f_assoc, inr_action, mappingCone.inr_map_f,
      moduleComponent_dgMap_assoc]

/-- Apply the cone construction to a strict square, with the full DG action. -/
def coneSquareMap : coneModule f ⟶ coneModule g :=
  ofPointwise (conePoint f g u v h) (cone_compatible f g u v h)

/-- Evaluation of the module square map is the usual map of cochain cones. -/
theorem coneSquareMap_component (x : Cᵒᵖ) :
    moduleComponent (coneSquareMap f g u v h) x = conePoint f g u v h x :=
  ofPointwise_component _ _ x

/-- A cone square with vertically trivial fibrations of modules induces a trivial fibration. -/
theorem coneSquareMap_trivial (hu : IsModuleTrivialFibration u) (hv : IsModuleTrivialFibration v) :
    IsModuleTrivialFibration (coneSquareMap f g u v h) := by
  intro x
  change QuasiIso (moduleComponent _ x) ∧ _
  rw [coneSquareMap_component]
  exact ⟨mappingCone.quasiIso_map _ _ _ _ _ (hu x).1 (hv x).1,
    mappingCone.map_f_surjective _ _ _ _ _ (hu x).2 (hv x).2⟩

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
