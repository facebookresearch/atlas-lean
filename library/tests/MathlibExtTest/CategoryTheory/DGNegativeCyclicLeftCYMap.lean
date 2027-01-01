/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGNegativeCyclicLeftCYMap

/-!
# Tests for the bimodule map of a negative-cyclic class
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.DGNegativeCyclicLeftCYMap

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.ShiftedTensorUnits
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
open CochainComplex.HomComplex

universe u

section ShiftedUnit

variable {k : Type u} [CommRing k] {n : ℤ}

/-- The scalar of `shiftedUnit n r` is `r`. -/
private theorem shiftedUnitScalar_shiftedUnit (r : k) :
    shiftedUnitScalar k n (shiftedUnit n r) = r :=
  ((𝟙_ (Cochains k)).shiftFunctorObjXIso n (-n) 0 (by omega)).inv_hom_id_apply r

/-- Cochain maps out of `k[n]` that agree at the generator agree in degree `-n`. -/
example {K : Cochains k} (φ ψ : (𝟙_ (Cochains k))⟦n⟧ ⟶ K)
    (h : φ.f (-n) (shiftedUnit n 1) = ψ.f (-n) (shiftedUnit n 1)) : φ.f (-n) = ψ.f (-n) := by
  ext u
  change φ.f (-n) u = ψ.f (-n) u
  rw [← shiftedUnitScalar_smul_shiftedUnit u, map_smul, map_smul, h]

/-- The generator itself is a cocycle. -/
example : ((𝟙_ (Cochains k))⟦n⟧).d (-n) (-n + 1) (shiftedUnit n 1) = 0 :=
  d_map_shiftedUnit (𝟙 _) _ _

end ShiftedUnit

variable {k : Type u} [Field k] {C : DGCat k} {D : EnvelopingModuleModel (diagonal C)}
  {F : FreeDiagonalSystem C} {P : BarDiagonalModel D F} {I : InverseDualModel P}
  {T : TraceMixedModel C} (E : TraceEvaluationModel P I T) {N : NegativeTraceModel T}
  (R : NegativeProjectionModel N) {n : ℤ} (a b : NegativeCYClass N n)

/-- The closed map is the trace evaluation of the `u^0` coefficient of the class at the
generator of `k[n]`. -/
example : (negative_cyclic_left_cy_map k C D F P I T E N R n a).hom =
    E.comparison.f (-n) (R.map.f (-n) (a.f (-n) (shiftedUnit n 1))) :=
  rfl

/-- The model is unique: the normalization at the generator determines the closed map, and the
component formula determines the map at every pair of objects. -/
example (M : LeftCYMapModel E R n a) :
    M = negative_cyclic_left_cy_map k C D F P I T E N R n a := by
  obtain ⟨hom, closed, normalized, component, component_eq⟩ := M
  obtain rfl : hom = (negative_cyclic_left_cy_map k C D F P I T E N R n a).hom := by
    have h := normalized (shiftedUnit n 1)
    rw [shiftedUnitScalar_shiftedUnit, one_smul] at h
    exact h.symm
  obtain rfl : component = (negative_cyclic_left_cy_map k C D F P I T E N R n a).component := by
    funext x y
    ext1 r
    rw [← cancel_mono ((P.module.toEnrichedFunctor.obj (moduleIndex C C x y)).shiftFunctorObjXIso
      (-n) r (r - n) (by omega)).hom, component_eq]
    exact ((negative_cyclic_left_cy_map k C D F P I T E N R n a).component_eq x y r).symm
  rfl

/-- The closed map is additive in the class. -/
example : (negative_cyclic_left_cy_map k C D F P I T E N R n (a + b)).hom =
    (negative_cyclic_left_cy_map k C D F P I T E N R n a).hom +
      (negative_cyclic_left_cy_map k C D F P I T E N R n b).hom := by
  simp [negative_cyclic_left_cy_map]

/-- The zero class gives the zero map. -/
example : (negative_cyclic_left_cy_map k C D F P I T E N R n 0).hom = 0 := by
  simp [negative_cyclic_left_cy_map]

/-- In degree `r` the map at a pair of objects is the closed map's component from `r` to `r - n`. -/
example (x : C) (y : Cᵒᵖ) (r : ℤ) :
    ((negative_cyclic_left_cy_map k C D F P I T E N R n a).component x y).f r ≫
      ((P.module.toEnrichedFunctor.obj (moduleIndex C C x y)).shiftFunctorObjXIso
        (-n) r (r - n) (by omega)).hom =
      (DGFunctor.dgApp k (-n) (moduleIndex C C x y)
        (negative_cyclic_left_cy_map k C D F P I T E N R n a).hom : Cochain _ _ (-n)).v
          r (r - n) (by omega) :=
  (negative_cyclic_left_cy_map k C D F P I T E N R n a).component_eq x y r

/-- The map at a pair of objects commutes with the differentials, that of the shift included. -/
example (x : C) (y : Cᵒᵖ) (r : ℤ) :
    ((negative_cyclic_left_cy_map k C D F P I T E N R n a).component x y).f r ≫
      ((P.module.toEnrichedFunctor.obj (moduleIndex C C x y))⟦-n⟧).d r (r + 1) =
      (I.replacement.module.toEnrichedFunctor.obj (moduleIndex C C x y)).d r (r + 1) ≫
        ((negative_cyclic_left_cy_map k C D F P I T E N R n a).component x y).f (r + 1) :=
  ((negative_cyclic_left_cy_map k C D F P I T E N R n a).component x y).comm r (r + 1)

end MathlibExtTest.CategoryTheory.DGNegativeCyclicLeftCYMap
