/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorBalance
public import MathlibExtTest.Algebra.Homology.DerivedBifunctor.IntegerSixNineScalarNaturality

/-!
# The six-nine class in the general derived balance comparison

The input is the raw common-total class already defined from `(3, -2)`.
The general balance readers place it in the two partial left derivations.
Native projective-resolution computing isomorphisms and the original
augmentation readouts give three and four; scalar two gives six and two.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace MathlibExtTest.DerivedBifunctor.IntegerSixNine

def firstModelReader : firstComplex.homology 1 ⟶ residue 9 :=
  firstComplex.homologyι 1 ≫ firstComplex.descOpcycles firstCoefficientReader 2
    (shape.prev_eq' (show shape.Rel 2 1 from rfl)) (by rw [firstComplex_d_two, zero_comp])

def secondModelReader : secondComplex.homology 1 ⟶ residue 6 :=
  secondComplex.homologyι 1 ≫ secondComplex.descOpcycles secondCoefficientReader 2
    (shape.prev_eq' (show shape.Rel 2 1 from rfl)) (by rw [secondComplex_d_two, zero_comp])

lemma firstModelReader_projection :
    HomologicalComplex.homologyMap firstProjection 1 ≫ firstModelReader =
      firstHomologyReader := by
  unfold firstModelReader firstHomologyReader
  rw [← Category.assoc, HomologicalComplex.homologyι_naturality, Category.assoc]
  congr 1
  apply (cancel_epi (commonTotal.pOpcycles 1)).1
  simp only [HomologicalComplex.p_opcyclesMap_assoc,
    HomologicalComplex.p_descOpcycles, firstDegreeReader]

lemma secondModelReader_projection :
    HomologicalComplex.homologyMap secondProjection 1 ≫ secondModelReader =
      secondHomologyReader := by
  unfold secondModelReader secondHomologyReader
  rw [← Category.assoc, HomologicalComplex.homologyι_naturality, Category.assoc]
  congr 1
  apply (cancel_epi (commonTotal.pOpcycles 1)).1
  simp only [HomologicalComplex.p_opcyclesMap_assoc,
    HomologicalComplex.p_descOpcycles, secondDegreeReader]

lemma firstDerivedReader_projection :
    (F.projectiveBifunctorFirstDerivedReader P Q 1).hom ≫
        (P.isoLeftDerivedObj (F.flip.obj (residue 9)) 1).hom =
      HomologicalComplex.homologyMap firstProjection 1 := by
  dsimp only [Functor.projectiveBifunctorFirstDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id,
    Category.comp_id, asIso_hom]
  exact (HomologicalComplex.homologyMap_comp
    (F.projectiveResolutionBifunctorRightTotalAugmentation P Q)
    (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).inv 1).symm

lemma secondDerivedReader_projection :
    (F.projectiveBifunctorSecondDerivedReader P Q 1).hom ≫
        (Q.isoLeftDerivedObj (F.obj (residue 6)) 1).hom =
      HomologicalComplex.homologyMap secondProjection 1 := by
  dsimp only [Functor.projectiveBifunctorSecondDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id,
    Category.comp_id, asIso_hom]
  exact (HomologicalComplex.homologyMap_comp
    (F.projectiveResolutionBifunctorLeftTotalAugmentation P Q)
    (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).inv 1).symm

def firstDerivedReadout : ((F.flip.obj (residue 9)).leftDerived 1).obj (residue 6) ⟶
    residue 9 :=
  (P.isoLeftDerivedObj (F.flip.obj (residue 9)) 1).hom ≫ firstModelReader

def secondDerivedReadout : ((F.obj (residue 6)).leftDerived 1).obj (residue 9) ⟶
    residue 6 :=
  (Q.isoLeftDerivedObj (F.obj (residue 6)) 1).hom ≫ secondModelReader

lemma firstDerivedReadout_characteristic :
    (F.projectiveBifunctorFirstDerivedReader P Q 1).hom ≫ firstDerivedReadout =
      firstHomologyReader := by
  rw [firstDerivedReadout, ← Category.assoc, firstDerivedReader_projection,
    firstModelReader_projection]

lemma secondDerivedReadout_characteristic :
    (F.projectiveBifunctorSecondDerivedReader P Q 1).hom ≫ secondDerivedReadout =
      secondHomologyReader := by
  rw [secondDerivedReadout, ← Category.assoc, secondDerivedReader_projection,
    secondModelReader_projection]

def firstDerivedClass := (F.projectiveBifunctorFirstDerivedReader P Q 1).hom commonClass
def secondDerivedClass := (F.projectiveBifunctorSecondDerivedReader P Q 1).hom commonClass

theorem firstDerivedClass_read : firstDerivedReadout firstDerivedClass = 3 := by
  change ((F.projectiveBifunctorFirstDerivedReader P Q 1).hom ≫ firstDerivedReadout)
    commonClass = 3
  rw [firstDerivedReadout_characteristic]
  exact commonClass_first_read

theorem secondDerivedClass_read : secondDerivedReadout secondDerivedClass = 4 := by
  change ((F.projectiveBifunctorSecondDerivedReader P Q 1).hom ≫ secondDerivedReadout)
    commonClass = 4
  rw [secondDerivedReadout_characteristic]
  exact commonClass_second_read

theorem balanced_commonClass :
    (F.projectiveBifunctorLeftDerivedBalanceIso P Q 1).hom firstDerivedClass =
      secondDerivedClass := by
  change ((F.projectiveBifunctorFirstDerivedReader P Q 1).hom ≫
    (F.projectiveBifunctorLeftDerivedBalanceIso P Q 1).hom) commonClass = _
  rw [F.projectiveBifunctorLeftDerivedBalanceIso_reader]
  rfl

theorem balancedClass_wrong_sign :
    secondDerivedReadout
      ((F.projectiveBifunctorLeftDerivedBalanceIso P Q 1).hom firstDerivedClass) ≠ 2 := by
  rw [balanced_commonClass, secondDerivedClass_read]
  decide

private lemma eval_map_two_id (G : C ⥤ C) [G.Additive] (X : C) (x : G.obj X) :
    (G.map ((2 : ℤ) • 𝟙 X)) x = (2 : ℤ) • x := by
  have hMap : G.map ((2 : ℤ) • 𝟙 X) = (2 : ℤ) • (𝟙 (G.obj X)) :=
    (Functor.map_zsmul G).trans
      (congrArg (fun f : G.obj X ⟶ G.obj X => (2 : ℤ) • f) (G.map_id X))
  have hEval (f : G.obj X ⟶ G.obj X) : ((2 : ℤ) • f) x = (2 : ℤ) • f x := by
    let evaluation : (G.obj X ⟶ G.obj X) →+ G.obj X :=
      { toFun := fun g => g x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact evaluation.map_zsmul (2 : ℤ) f
  exact (congrArg (fun f : G.obj X ⟶ G.obj X => f x) hMap).trans
    ((hEval (𝟙 (G.obj X))).trans
      (congrArg (fun y : G.obj X => (2 : ℤ) • y) (ModuleCat.id_apply (G.obj X) x)))

def firstDerivedTwo :=
  ((F.flip.obj (residue 9)).leftDerived 1).map sourceTwo

theorem firstDerivedTwo_class : firstDerivedTwo firstDerivedClass =
    (2 : ℤ) • firstDerivedClass := by
  let G : C ⥤ C := (F.flip.obj (residue 9)).leftDerived 1
  let _ : G.Additive := CategoryTheory.leftDerived_additive (F.flip.obj (residue 9)) 1
  exact eval_map_two_id G (residue 6) firstDerivedClass

theorem firstDerivedTwo_read : firstDerivedReadout (firstDerivedTwo firstDerivedClass) = 6 := by
  rw [firstDerivedTwo_class, map_zsmul, firstDerivedClass_read]
  decide

theorem balancedDerivedTwo_read :
    secondDerivedReadout ((F.projectiveBifunctorLeftDerivedBalanceIso P Q 1).hom
      (firstDerivedTwo firstDerivedClass)) = 2 := by
  rw [firstDerivedTwo_class, map_zsmul, balanced_commonClass,
    map_zsmul, secondDerivedClass_read]
  decide

theorem firstDerivedTwo_commonTotal :
    (F.projectiveBifunctorFirstDerivedReader P Q 1).hom
        ((HomologicalComplex.homologyMap totalTwo 1) commonClass) =
      firstDerivedTwo firstDerivedClass := by
  rw [totalTwo_commonClass, map_zsmul, firstDerivedTwo_class]
  rfl

theorem balancedDerivedTwo_commonTotal :
    (F.projectiveBifunctorLeftDerivedBalanceIso P Q 1).hom
        (firstDerivedTwo firstDerivedClass) =
      (F.projectiveBifunctorSecondDerivedReader P Q 1).hom
        ((HomologicalComplex.homologyMap totalTwo 1) commonClass) := by
  rw [firstDerivedTwo_class, map_zsmul, balanced_commonClass,
    totalTwo_commonClass, map_zsmul]
  rfl

end MathlibExtTest.DerivedBifunctor.IntegerSixNine
