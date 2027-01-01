/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.AlgebraicTopology.AlternatingSingleTotal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Module.ULift
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.Data.ZMod.Basic

/-!
# The alternating-face total over ZMod 6

The simplicial module is constant at the lifted regular ZMod 6 module. The degree-one
comparison reads the coefficient of the retained bicomplex summand, and multiplication
by two changes that readout from one to two. In degree two the signed boundary of one
is one in the retained degree-one summand, since the three faces contribute 1 - 1 + 1.
The unsigned sum would give three.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace AlternatingSingleTotalTests

private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private abbrev C := ModuleCat.{1} R
private abbrev shape := ComplexShape.down ℕ
private abbrev coefficient : C := ModuleCat.of R U

private abbrev X : SimplicialObject C := (Functor.const SimplexCategoryᵒᵖ).obj coefficient
private abbrev A := (AlgebraicTopology.alternatingFaceMapComplex C).obj X
private abbrev B₀ := HomologicalComplex₂.singleMapBicomplexFunctorDownNat.obj A
private abbrev B := (AlgebraicTopology.alternatingSingleBicomplexFunctor C).obj X
private abbrev T := HomologicalComplex₂.totalFunctor C shape shape shape

private def a : B₀ ≅ B :=
  (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
    (ChainComplex.single₀ C)).app X

private abbrev e := AlgebraicTopology.alternatingSingleTotalIso C X
private abbrev singleCoordinate := HomologicalComplex.singleObjXSelf shape 0 (A.X 1)

private def rowPoint (r : R) : (T.obj B₀).X 1 :=
  (B₀.ιTotal shape 1 0 1 rfl).hom (singleCoordinate.inv.hom (ULift.up r : U))

private def totalPoint (r : R) : (T.obj B).X 1 :=
  ((T.map a.hom).f 1).hom (rowPoint r)

private lemma a_cancel : T.map a.hom ≫ e.hom =
    (HomologicalComplex₂.single₀MapTotalIso A).hom := by
  let b : T.obj B₀ ⟶ A := (HomologicalComplex₂.single₀MapTotalIso A).hom
  change T.map a.hom ≫ (T.map a.inv ≫ b) = b
  have hmap : T.map a.hom ≫ T.map a.inv = 𝟙 (T.obj B₀) := (T.mapIso a).hom_inv_id
  calc
    _ = (T.map a.hom ≫ T.map a.inv) ≫ b := (Category.assoc _ _ b).symm
    _ = 𝟙 (T.obj B₀) ≫ b :=
      congrArg (fun g : T.obj B₀ ⟶ T.obj B₀ => g ≫ b) hmap
    _ = b := Category.id_comp b

private lemma totalPoint_value (r : R) :
    (e.hom.f 1).hom (totalPoint r) = (ULift.up r : U) := by
  have h := HomologicalComplex.congr_hom a_cancel 1
  have hv := ConcreteCategory.congr_hom h (rowPoint r)
  change (e.hom.f 1).hom (totalPoint r) =
    ((HomologicalComplex₂.single₀MapTotalIso A).hom.f 1).hom (rowPoint r) at hv
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_comp_singleMapTotalIsoDownNat_hom_single A 1)
    (singleCoordinate.inv.hom (ULift.up r : U))
  change ((HomologicalComplex₂.single₀MapTotalIso A).hom.f 1).hom (rowPoint r) =
    singleCoordinate.hom.hom (singleCoordinate.inv.hom (ULift.up r : U)) at hi
  exact hv.trans (hi.trans (ModuleCat.hom_inv_apply singleCoordinate (ULift.up r : U)))

private def coefficientDouble : coefficient ⟶ coefficient :=
  ModuleCat.ofHom (X := coefficient) (Y := coefficient)
    ((2 : R) • (LinearMap.id : U →ₗ[R] U))

private def f : X ⟶ X := (Functor.const SimplexCategoryᵒᵖ).map coefficientDouble
private abbrev totalMap := (AlgebraicTopology.alternatingSingleTotalFunctor C).map f

private lemma faceMap_value (r : R) :
    (((AlgebraicTopology.alternatingFaceMapComplex C).map f).f 1).hom (ULift.up r : U) =
      (ULift.up (2 * r) : U) := by
  change coefficientDouble.hom (ULift.up r : U) = (ULift.up (2 * r) : U)
  rfl

private lemma mapped_total_value :
    (e.hom.f 1).hom ((totalMap.f 1).hom (totalPoint 1)) = (ULift.up (2 : R) : U) := by
  have h := HomologicalComplex.congr_hom
    (AlgebraicTopology.alternatingSingleTotalIso_naturality C f) 1
  have hv := ConcreteCategory.congr_hom h (totalPoint 1)
  change (e.hom.f 1).hom ((totalMap.f 1).hom (totalPoint 1)) =
    (((AlgebraicTopology.alternatingFaceMapComplex C).map f).f 1).hom
      ((e.hom.f 1).hom (totalPoint 1)) at hv
  rw [totalPoint_value, faceMap_value, mul_one] at hv
  exact hv

example : (e.hom.f 1).hom (totalPoint 1) = (ULift.up (1 : R) : U) := totalPoint_value 1

example : totalPoint 1 ≠ 0 := by
  intro h
  let readPoint : (T.obj B).X 1 →ₗ[R] U := (e.hom.f 1).hom
  have hzero : readPoint (totalPoint 1) = 0 :=
    (congrArg (fun z : (T.obj B).X 1 => readPoint z) h).trans readPoint.map_zero
  have hv : readPoint (totalPoint 1) = (ULift.up (1 : R) : U) := totalPoint_value 1
  exact (by decide : (1 : R) ≠ 0) (congrArg ULift.down (hv.symm.trans hzero))

example : (e.hom.f 1).hom ((totalMap.f 1).hom (totalPoint 1)) =
    (ULift.up (2 : R) : U) := mapped_total_value

example : (totalMap.f 1).hom (totalPoint 1) ≠ totalPoint 1 := by
  intro h
  have hv := congrArg (e.hom.f 1).hom h
  rw [mapped_total_value, totalPoint_value] at hv
  exact (by decide : (2 : R) ≠ 1) (congrArg ULift.down hv)

example : totalMap ≫ e.hom = e.hom ≫ (AlgebraicTopology.alternatingFaceMapComplex C).map f :=
  AlgebraicTopology.alternatingSingleTotalIso_naturality C f

example : (((AlgebraicTopology.alternatingSingleTotalNatIso C).hom.app X).f 1).hom
    (totalPoint 1) = (ULift.up (1 : R) : U) := totalPoint_value 1


private lemma boundaryTwoOne : A.d 2 1 = 𝟙 coefficient := by
  have faces (i : Fin 3) : X.δ (n := 1) i = 𝟙 coefficient := rfl
  have sign₀ : (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) = 1 := by decide
  have sign₁ : (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) = -1 := by decide
  have sign₂ : (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) = 1 := by decide
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d X 1]
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD, faces]
  change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • (𝟙 coefficient : coefficient ⟶ coefficient)) =
    𝟙 coefficient
  rw [Fin.sum_univ_three (fun i : Fin 3 =>
    (-1 : ℤ) ^ (i : ℕ) • (𝟙 coefficient : coefficient ⟶ coefficient))]
  simp only [sign₀, sign₁, sign₂, one_zsmul, neg_one_zsmul, add_neg_cancel, zero_add]

example :
    ((T.obj B).d 2 1).hom ((e.inv.f 2).hom (ULift.up (1 : R) : U)) = totalPoint 1 := by
  let x : A.X 2 := ULift.up (1 : R)
  have square := ConcreteCategory.congr_hom (e.inv.comm 2 1) x
  change ((T.obj B).d 2 1).hom ((e.inv.f 2).hom x) =
    (e.inv.f 1).hom ((A.d 2 1).hom x) at square
  have value : (A.d 2 1).hom x = (ULift.up (1 : R) : U) :=
    ConcreteCategory.congr_hom boundaryTwoOne x
  have cancel := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom e.hom_inv_id 1) (totalPoint 1)
  change (e.inv.f 1).hom ((e.hom.f 1).hom (totalPoint 1)) = totalPoint 1 at cancel
  exact square.trans ((congrArg (e.inv.f 1).hom (value.trans (totalPoint_value 1).symm)).trans
    cancel)

end AlternatingSingleTotalTests
