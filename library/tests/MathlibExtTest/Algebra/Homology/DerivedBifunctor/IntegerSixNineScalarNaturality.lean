/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.DerivedBifunctor.IntegerSixNineAugmentationReaders

/-!
# Scalar-two naturality of the integral common-total class

The multiplication-by-two lift on the six-residue resolution induces
the native bicomplex and total maps. It sends the already formed class
to twice that class, whose augmentation readers give six and two.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace MathlibExtTest.DerivedBifunctor.IntegerSixNine

local instance (D : HomologicalComplex₂ C shape shape) : D.HasTotal shape :=
  HomologicalComplex₂.hasTotalDownNat D

def bicomplexTwo : B ⟶ B :=
  ((F.mapBifunctorHomologicalComplex shape shape).map liftTwo).app Q.complex

def totalTwo : commonTotal ⟶ commonTotal :=
  HomologicalComplex₂.total.map bicomplexTwo shape

lemma bicomplexTwo_component (p q : ℕ) :
    (bicomplexTwo.f p).f q = (2 : ℤ) • 𝟙 ((B.X p).X q) := by
  change (F.map (liftTwo.f p)).app (Q.complex.X q) = _
  simp only [liftTwo, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f,
    Functor.map_zsmul, NatTrans.app_zsmul]
  have hId :
      (F.map (𝟙 (P.complex.X p))).app (Q.complex.X q) = 𝟙 ((B.X p).X q) :=
    (congrArg
      (fun t : F.obj (P.complex.X p) ⟶ F.obj (P.complex.X p) => t.app (Q.complex.X q))
      (F.map_id (P.complex.X p))).trans (NatTrans.id_app _ _)
  exact congrArg (fun f : (B.X p).X q ⟶ (B.X p).X q => (2 : ℤ) • f) hId

lemma rawCycleMap_two : rawCycleMap ≫ totalTwo.f 1 = (2 : ℤ) • rawCycleMap := by
  let component : commonTotal.X 1 ⟶ commonTotal.X 1 := totalTwo.f 1
  let firstInclusion := B.ιTotal shape 1 0 1 rfl
  let secondInclusion := B.ιTotal shape 0 1 1 rfl
  let firstPart : integral ⟶ commonTotal.X 1 := firstTermMap 3 ≫ firstInclusion
  let secondPart : integral ⟶ commonTotal.X 1 := secondTermMap (-2) ≫ secondInclusion
  change (firstPart + secondPart) ≫ component = (2 : ℤ) • (firstPart + secondPart)
  have hInclusion (p q : ℕ) (h : ComplexShape.π shape shape shape (p, q) = 1) :
      B.ιTotal shape p q 1 h ≫ component = (2 : ℤ) • B.ιTotal shape p q 1 h := by
    let i : (B.X p).X q ⟶ commonTotal.X 1 := B.ιTotal shape p q 1 h
    have hMap : i ≫ component = (bicomplexTwo.f p).f q ≫ i :=
      HomologicalComplex₂.ιTotal_map (K := B) (L := B) bicomplexTwo shape p q 1 h
    have hComponent : (bicomplexTwo.f p).f q ≫ i =
        (((2 : ℤ) • 𝟙 ((B.X p).X q)) : (B.X p).X q ⟶ (B.X p).X q) ≫ i :=
      congrArg (fun f : (B.X p).X q ⟶ (B.X p).X q => f ≫ i) (bicomplexTwo_component p q)
    exact hMap.trans (hComponent.trans
      ((Preadditive.zsmul_comp (𝟙 ((B.X p).X q)) i 2).trans
        (congrArg (fun f : (B.X p).X q ⟶ commonTotal.X 1 => (2 : ℤ) • f)
          (Category.id_comp i))))
  have hPart {X : C} (f : integral ⟶ X) (i : X ⟶ commonTotal.X 1)
      (hi : i ≫ component = (2 : ℤ) • i) :
      (f ≫ i) ≫ component = (2 : ℤ) • (f ≫ i) :=
    (Category.assoc f i component).trans
      ((congrArg (fun g : X ⟶ commonTotal.X 1 => f ≫ g) hi).trans
        (Preadditive.comp_zsmul f i 2))
  have hFirst : firstPart ≫ component = (2 : ℤ) • firstPart :=
    hPart (firstTermMap 3) firstInclusion (hInclusion 1 0 rfl)
  have hSecond : secondPart ≫ component = (2 : ℤ) • secondPart :=
    hPart (secondTermMap (-2)) secondInclusion (hInclusion 0 1 rfl)
  exact (Preadditive.add_comp integral (commonTotal.X 1) (commonTotal.X 1)
    firstPart secondPart component).trans
    ((congrArg₂ (fun f g : integral ⟶ commonTotal.X 1 => f + g) hFirst hSecond).trans
      (smul_add (2 : ℤ) firstPart secondPart).symm)

lemma commonCycleMap_two :
    commonCycleMap ≫ HomologicalComplex.cyclesMap totalTwo 1 =
      (2 : ℤ) • commonCycleMap := by
  apply (cancel_mono (commonTotal.iCycles 1)).1
  simpa only [Category.assoc, HomologicalComplex.cyclesMap_i,
    commonCycleMap, HomologicalComplex.liftCycles_i_assoc,
    zsmul_comp, HomologicalComplex.liftCycles_i] using rawCycleMap_two

lemma commonClassMap_two :
    commonClassMap ≫ HomologicalComplex.homologyMap totalTwo 1 =
      (2 : ℤ) • commonClassMap := by
  simp only [commonClassMap, Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [← Category.assoc, commonCycleMap_two, zsmul_comp]

theorem totalTwo_commonClass :
    (HomologicalComplex.homologyMap totalTwo 1) commonClass = (2 : ℤ) • commonClass := by
  change (commonClassMap ≫ HomologicalComplex.homologyMap totalTwo 1) (1 : ℤ) =
    ((2 : ℤ) • commonClassMap) (1 : ℤ)
  exact congrArg (fun f : integral ⟶ commonTotal.homology 1 => f (1 : ℤ)) commonClassMap_two

theorem totalTwo_first_read :
    firstHomologyReader ((HomologicalComplex.homologyMap totalTwo 1) commonClass) = 6 := by
  rw [totalTwo_commonClass, map_zsmul, commonClass_first_read]
  decide

theorem totalTwo_second_read :
    secondHomologyReader ((HomologicalComplex.homologyMap totalTwo 1) commonClass) = 2 := by
  rw [totalTwo_commonClass, map_zsmul, commonClass_second_read]
  decide

theorem totalTwo_commonClass_ne_zero :
    (HomologicalComplex.homologyMap totalTwo 1) commonClass ≠ 0 := by
  intro h
  have hz : (6 : ZMod 9) = 0 := by
    rw [← totalTwo_first_read, h, map_zero]
  exact (by decide : (6 : ZMod 9) ≠ 0) hz

lemma liftTwo_augmentation_full :
    liftTwo ≫ P.π = P.π ≫ (ChainComplex.single₀ C).map sourceTwo := by
  simp only [liftTwo, sourceTwo, Functor.map_zsmul, zsmul_comp, comp_zsmul, Category.id_comp]
  have hId : (ChainComplex.single₀ C).map (𝟙 (residue 6)) =
      𝟙 ((ChainComplex.single₀ C).obj (residue 6)) :=
    (ChainComplex.single₀ C).map_id (residue 6)
  have hComp : P.π ≫ (ChainComplex.single₀ C).map (𝟙 (residue 6)) = P.π :=
    (congrArg (fun f : ((ChainComplex.single₀ C).obj (residue 6)) ⟶
      ((ChainComplex.single₀ C).obj (residue 6)) => P.π ≫ f) hId).trans (Category.comp_id P.π)
  exact (congrArg (fun f : P.complex ⟶ ((ChainComplex.single₀ C).obj (residue 6)) =>
    (2 : ℤ) • f) hComp).symm

end MathlibExtTest.DerivedBifunctor.IntegerSixNine
