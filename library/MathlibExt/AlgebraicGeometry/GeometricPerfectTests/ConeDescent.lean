/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.DiskCoordinates
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.SphereMaps

/-! # A degree `-1` homotopy `a` with `da = f ≫ b` extends `b` to a map out of the cone of `f` -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {A B N : RightModule k C}

/-- The coefficient cochain of a closed module map is the cochain of its evaluated map. -/
theorem cycle_app (f : A ⟶ B) (x : Cᵒᵖ) : DGFunctor.dgApp k 0 x (moduleCycle f) =
    Cochain.ofHom (moduleComponent f x) := by
  rw [moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom]
  exact Cochain.ext₀ _ _ fun _ ↦ rfl

variable (f : A ⟶ B) (a : DGHom k (-1) A N) (b : B ⟶ N)
    (h : dgDifferential k (-1) a = moduleCycle (f ≫ b))

include h in
private theorem pointEq (x : Cᵒᵖ) : δ (-1) 0 (DGFunctor.dgApp k (-1) x a : Cochain _ _ (-1)) =
    Cochain.ofHom (moduleComponent f x ≫ moduleComponent b x) := by
  exact (component_delta a x).trans ((congrArg (DGFunctor.dgApp k 0 x) h).trans
    ((cycle_app (f ≫ b) x).trans (congrArg Cochain.ofHom (moduleComponent_comp f b x))))

private abbrev descAt (x : Cᵒᵖ) := mappingCone.desc (moduleComponent f x)
  (DGFunctor.dgApp k (-1) x a : Cochain _ _ (-1)) (moduleComponent b x) (pointEq f a b h x)

private theorem desc_compatible : MapCompatible (coneModule f) N (descAt f a b h) := by
  intro x y p g i j hij
  rw [coneModule_dgMap_v]
  change coneAction f x y p i j hij g ≫ (descAt f a b h y).f j =
    (descAt f a b h x).f i ≫ (N.toEnrichedFunctor.dgMap p g : Cochain _ _ p).v i j hij
  apply mappingCone.ext_from (moduleComponent f x) (i + 1) i rfl
  · rw [inl_action_assoc, Linear.units_smul_comp, Category.assoc, mappingCone.inl_v_desc_f,
      mappingCone.inl_v_desc_f_assoc]
    have e := component_w a g (i + 1) (j + 1) i j (by omega) (by omega) (by omega)
    simpa only [mul_neg_one, Int.negOnePow_neg] using! e
  · rw [inr_action_assoc, mappingCone.inr_f_desc_f, mappingCone.inr_f_desc_f_assoc]
    exact moduleComponent_dgMap b g i j hij

/-- A module homotopy on the composite extends the target map across the cone. -/
def descendCone : coneModule f ⟶ N :=
  ofPointwise (descAt f a b h) (desc_compatible f a b h)

private theorem desc_component (x : Cᵒᵖ) :
    moduleComponent (descendCone f a b h) x = descAt f a b h x :=
  ofPointwise_component _ (desc_compatible f a b h) x

/-- The first cochain of cone descent is the given homotopy. -/
@[reassoc] theorem inl_desc (x : Cᵒᵖ) (i j : ℤ) (hij : i + -1 = j) :
    (mappingCone.inl (moduleComponent f x)).v i j hij ≫
        (moduleComponent (descendCone f a b h) x).f j =
      (DGFunctor.dgApp k (-1) x a : Cochain _ _ (-1)).v i j hij := by
  rw [desc_component f a b h x]
  exact mappingCone.inl_v_desc_f _ _ _ _ _ _ _

/-- Cone descent restricts to the given map on the target block. -/
@[reassoc] theorem inr_desc (x : Cᵒᵖ) (i : ℤ) :
    (mappingCone.inr (moduleComponent f x)).f i ≫ (moduleComponent (descendCone f a b h) x).f i =
      (moduleComponent b x).f i := by
  rw [desc_component f a b h x]
  exact mappingCone.inr_f_desc_f _ _ _ _ _

end MathlibExt.CategoryTheory.DGModuleCells
