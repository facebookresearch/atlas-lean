/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ShiftFamilies

/-! # Graded coordinates of maps to a cone of right DG modules -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleShifts CochainComplex CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {P A B : RightModule k C}

/-- Projection of the cone action to the shifted input block. -/
@[reassoc] theorem coneAction_fst (q : A ⟶ B) (x y : Cᵒᵖ) (p i j : ℤ)
    (hij : i + p = j) (a : DGHom k p x y) :
    coneAction q x y p i j hij a ≫ (mappingCone.fst (moduleComponent q y)).1.v j (j + 1) rfl =
      p.negOnePow • ((mappingCone.fst (moduleComponent q x)).1.v i (i + 1) rfl ≫
        (A.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (i + 1) (j + 1) (by omega)) := by
  simp [coneAction, Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]

/-- Projection of the cone action to the output block. -/
@[reassoc] theorem coneAction_snd (q : A ⟶ B) (x y : Cᵒᵖ) (p i j : ℤ)
    (hij : i + p = j) (a : DGHom k p x y) :
    coneAction q x y p i j hij a ≫ (mappingCone.snd (moduleComponent q y)).v j j (add_zero _) =
      (mappingCone.snd (moduleComponent q x)).v i i (add_zero _) ≫
        (B.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j hij := by
  simp [coneAction, Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]

/-- The second cone coordinate is a homogeneous natural transformation, not necessarily a closed
module map. -/
def coneSecond (q : A ⟶ B) : DGHom k 0 (coneModule q) B := by
  refine (DGFunctor.dgHomEquiv k (coneModule q) B 0).symm ?_
  let η (x : Cᵒᵖ) :
      Cochain ((coneModule q).toEnrichedFunctor.obj x) (B.toEnrichedFunctor.obj x) 0 :=
    mappingCone.snd (moduleComponent q x)
  refine ⟨η, DGFunctor.mem_natTransSubmodule.2 <| (isNatural_iff_componentNatural
    (P := coneModule q) (B := B) (b := η)).2 <| (zeroNatural_iff (b := η)).2 ?_⟩
  intro x y p a i
  exact (congrArg (· ≫ (mappingCone.snd (moduleComponent q y)).v (i + p) (i + p) (add_zero _))
    (coneModule_dgMap_v q x y p i (i + p) rfl a)).trans (coneAction_snd q x y p i (i + p) rfl a)

/-- The second module coordinate evaluates to the second cochain coordinate of the mapping cone. -/
theorem coneSecond_app (q : A ⟶ B) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (coneSecond q) = mappingCone.snd (moduleComponent q x) := by
  unfold coneSecond
  exact DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
