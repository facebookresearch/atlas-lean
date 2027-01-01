/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShiftedTensorUnits
public import MathlibExt.CategoryTheory.DGCalabiYauMapModels
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# The bimodule map of a negative-cyclic class

A negative-cyclic class of a DG category `C` over a field `k` is a cochain map `a` from the shifted
coefficient unit `k[n]` to the completed negative-cyclic complex of `C`. Followed by the `u^0`
projection and the trace evaluation, `a` is a cochain map from `k[n]` to the complex of maps from
the projective replacement of the inverse dualizing bimodule of `C` to the projective bar diagonal
of `C`. This file provides the closed degree `-n` map between these bimodules that is the value of
this composite at the generator of `k[n]`, together with the cochain maps into the shift by `-n`
that it gives at every pair of objects. The definition is `negative_cyclic_left_cy_map`, which keeps
the full name of the wanted definition it provides (hence `nolint defsWithUnderscore` on it).

The models are those of `DGCalabiYauMapModels`, which gives their references. The two theorems on
`k[n]` hold over every commutative ring.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCalabiYauMapModels

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.ShiftedTensorUnits

universe u

variable {k : Type u} [CommRing k] {n : ℤ}

/-- Let `k` be a commutative ring and `n` an integer. Every element `u` of degree `-n` of the
shifted coefficient unit `k[n]` is its scalar `shiftedUnitScalar k n u` times the generator
`shiftedUnit n 1`. -/
theorem shiftedUnitScalar_smul_shiftedUnit (u : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    shiftedUnitScalar k n u • shiftedUnit n (1 : k) = u := by
  rw [shiftedUnit, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  exact ((𝟙_ (Cochains k)).shiftFunctorObjXIso n (-n) 0 (by omega)).hom_inv_id_apply u

/-- Let `k` be a commutative ring, `n` an integer and `K` a cochain complex of `k`-modules. A
cochain map from the shifted coefficient unit `k[n]` to `K` sends `shiftedUnit n r` to a cocycle of
`K`, for every scalar `r`. -/
theorem d_map_shiftedUnit {K : Cochains k} (φ : (𝟙_ (Cochains k))⟦n⟧ ⟶ K) (j : ℤ) (r : k) :
    K.d (-n) j (φ.f (-n) (shiftedUnit n r)) = 0 := by
  rw [← ModuleCat.comp_apply, φ.comm, CochainComplex.shiftFunctor_obj_d',
    show (𝟙_ (Cochains k)).d (-n + n) (j + n) = 0 from rfl, smul_zero, Limits.zero_comp]
  rfl

end MathlibExt.CategoryTheory.DGCalabiYauMapModels

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open _root_.CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.ShiftedTensorUnits
open CochainComplex.HomComplex

universe u

/-- Extract the fixed degree -n module map from the actual negative-cyclic class. -/
@[nolint defsWithUnderscore]
def negative_cyclic_left_cy_map (k : Type u) [Field k] (C : DGCat k)
    (D : EnvelopingModuleModel (diagonal C)) (F : FreeDiagonalSystem C)
    (P : BarDiagonalModel D F) (I : InverseDualModel P) (T : TraceMixedModel C)
    (E : TraceEvaluationModel P I T) (N : NegativeTraceModel T) (R : NegativeProjectionModel N)
    (n : ℤ) (a : NegativeCYClass N n) : LeftCYMapModel E R n a where
  hom := (a ≫ R.map ≫ E.comparison).f (-n) (shiftedUnit n 1)
  closed := d_map_shiftedUnit _ _ _
  normalized u := by rw [← map_smul, shiftedUnitScalar_smul_shiftedUnit]
  component x y := Cocycle.equivHomShift.symm <|
    Cocycle.mk (DGFunctor.dgApp k (-n) (moduleIndex C C x y)
      ((a ≫ R.map ≫ E.comparison).f (-n) (shiftedUnit n 1))) (-n + 1) rfl <| by
        rw [← dgDifferential_linearHomComplex, ← DGFunctor.dgApp_dgDifferential,
          show dgDifferential k (-n) _ = 0 from d_map_shiftedUnit _ _ _, map_zero]
  component_eq x y r := by
    rw [Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe,
      Cochain.rightShift_v _ (-n) 0 _ r r _ (r - n) (by omega), Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
