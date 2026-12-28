/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ModuleConeMap
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ConePair

/-! # Construct and evaluate the degree `-1` inclusion into the cone of a module map `f : A ⟶ B` -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels MathlibExt.CategoryTheory.DGModuleShifts

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {A B : RightModule k C}

/-- The first inclusion in a cone is a homogeneous module map of degree `-1`. -/
def coneFirst (f : A ⟶ B) : DGHom k (-1) A (coneModule f) := by
  let η (x : Cᵒᵖ) : Cochain (A.toEnrichedFunctor.obj x) ((coneModule f).toEnrichedFunctor.obj x)
      (-1) := mappingCone.inl (moduleComponent f x)
  refine (DGFunctor.dgHomEquiv k A (coneModule f) (-1)).symm ⟨η, DGFunctor.mem_natTransSubmodule.2
    ((isNatural_iff_componentNatural (P := A) (B := coneModule f) (b := η)).2 ?_)⟩
  intro x y p a i
  have aux (m j j' : ℤ) (hm : i + p = m) (hi : j + 1 = i) (hi' : j' + 1 = m) :
      (p * (-1)).negOnePow • ((A.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i m hm ≫
        (mappingCone.inl (moduleComponent f y)).v m j' (by omega)) =
          (mappingCone.inl (moduleComponent f x)).v i j (by omega) ≫
            ((coneModule f).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v j j' (by omega) := by
    rw [coneModule_dgMap_v, mul_neg_one, Int.negOnePow_neg]
    subst hi hi'
    exact (inl_action f p j j' (by omega) a).symm
  exact aux (i + p) (i + -1) (i + p + -1) rfl (by omega) (by omega)

/-- The homogeneous inclusion evaluates to the first inclusion of cochain cones. -/
theorem coneFirst_app (f : A ⟶ B) (x : Cᵒᵖ) :
    DGFunctor.dgApp k (-1) x (coneFirst f) = mappingCone.inl (moduleComponent f x) := by
  unfold coneFirst
  exact DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

end MathlibExt.CategoryTheory.DGModuleCells
