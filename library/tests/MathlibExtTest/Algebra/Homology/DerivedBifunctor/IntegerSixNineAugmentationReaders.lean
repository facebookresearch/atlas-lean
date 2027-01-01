/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.DerivedBifunctor.IntegerSixNineCommonCycle

/-!
# The original augmentation readers of the six-nine cycle

The two augmentation maps of the common total send its raw degree-one
cycle to the original mapped resolutions. Their integral unitors read
three in `ZMod 9` and minus two, hence four, in `ZMod 6`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

namespace MathlibExtTest.DerivedBifunctor.IntegerSixNine

local instance (D : HomologicalComplex₂ C shape shape) : D.HasTotal shape :=
  HomologicalComplex₂.hasTotalDownNat D

abbrev firstComplex := ((F.flip.obj (residue 9)).mapHomologicalComplex shape).obj P.complex
abbrev secondComplex := ((F.obj (residue 6)).mapHomologicalComplex shape).obj Q.complex

abbrev firstTarget := ((F.mapBifunctorHomologicalComplex shape shape).obj P.complex).obj
  ((ChainComplex.single₀ C).obj (residue 9))
abbrev secondTarget := ((F.mapBifunctorHomologicalComplex shape shape).obj
  ((ChainComplex.single₀ C).obj (residue 6))).obj Q.complex

def firstProjection : commonTotal ⟶ firstComplex :=
  F.projectiveResolutionBifunctorRightTotalAugmentation P Q ≫
    (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).inv

def secondProjection : commonTotal ⟶ secondComplex :=
  F.projectiveResolutionBifunctorLeftTotalAugmentation P Q ≫
    (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).inv

def firstAugmentedMap : integral ⟶ firstComplex.X 1 :=
  quotientMap 9 ≫ ModuleCat.ofHom (TensorProduct.mk ℤ ℤ (ZMod 9) 3)

def secondAugmentedMap : integral ⟶ secondComplex.X 1 :=
  ModuleCat.ofHom (TensorProduct.mk ℤ (ZMod 6) ℤ (-2))

lemma rawCycleMap_rightAugmentation :
    rawCycleMap ≫ (F.projectiveResolutionBifunctorRightTotalAugmentation P Q).f 1 =
      firstAugmentedMap ≫ (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).hom.f 1 := by
  let augmentation : B ⟶ firstTarget := F.projectiveResolutionBifunctorRightAugmentation P Q
  let totalComponent : commonTotal.X 1 ⟶ (firstTarget.total shape).X 1 :=
    (HomologicalComplex₂.total.map augmentation shape).f 1
  let firstInclusion := B.ιTotal shape 1 0 1 rfl
  let secondInclusion := B.ιTotal shape 0 1 1 rfl
  let targetInclusion := firstTarget.ιTotal shape 1 0 1 rfl
  let otherInclusion := firstTarget.ιTotal shape 0 1 1 rfl
  let firstPart : integral ⟶ commonTotal.X 1 := firstTermMap 3 ≫ firstInclusion
  let secondPart : integral ⟶ commonTotal.X 1 := secondTermMap (-2) ≫ secondInclusion
  rw [F.projectiveResolutionBifunctorRightSingleTotalIso_hom_f]
  change (firstPart + secondPart) ≫ totalComponent = firstAugmentedMap ≫ targetInclusion
  have hFirst : firstInclusion ≫ totalComponent = (augmentation.f 1).f 0 ≫ targetInclusion :=
    HomologicalComplex₂.ιTotal_map (K := B) (L := firstTarget) augmentation shape 1 0 1 rfl
  have hSecond : secondInclusion ≫ totalComponent = (augmentation.f 0).f 1 ≫ otherInclusion :=
    HomologicalComplex₂.ιTotal_map (K := B) (L := firstTarget) augmentation shape 0 1 1 rfl
  have hAugmentation : (augmentation.f 0).f 1 = 0 := by
    change ((F.projectiveResolutionBifunctorRightAugmentation P Q).f 0).f 1 = 0
    rw [F.projectiveResolutionBifunctorRightAugmentation_f_f, Q.π_f_succ 0, Functor.map_zero]
    rfl
  have hValue : firstTermMap 3 ≫ (augmentation.f 1).f 0 = firstAugmentedMap := by
    have hMap : (augmentation.f 1).f 0 =
        (F.obj (P.complex.X 1)).map (quotientMap 9) :=
      (F.projectiveResolutionBifunctorRightAugmentation_f_f P Q 1 0).trans
        (congrArg (F.obj (P.complex.X 1)).map (resolution_augmentation 9 (by decide)))
    exact (congrArg (fun f => firstTermMap 3 ≫ f) hMap).trans (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      rfl)
  have hR : firstPart ≫ totalComponent = firstAugmentedMap ≫ targetInclusion := by
    change (firstTermMap 3 ≫ firstInclusion) ≫ totalComponent = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => firstTermMap 3 ≫ f) hFirst).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ targetInclusion) hValue)))
  have hZ : secondPart ≫ totalComponent = 0 := by
    have hKilled : secondInclusion ≫ totalComponent = 0 :=
      (hSecond.trans (congrArg (fun f => f ≫ otherInclusion) hAugmentation)).trans
        (Limits.HasZeroMorphisms.zero_comp _ otherInclusion)
    change (secondTermMap (-2) ≫ secondInclusion) ≫ totalComponent = 0
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => secondTermMap (-2) ≫ f) hKilled).trans
        (Limits.HasZeroMorphisms.comp_zero (secondTermMap (-2)) ((firstTarget.total shape).X 1)))
  exact (Preadditive.add_comp integral (commonTotal.X 1) ((firstTarget.total shape).X 1)
    firstPart secondPart totalComponent).trans
    ((congrArg₂ (fun f g : integral ⟶ (firstTarget.total shape).X 1 => f + g) hR hZ).trans
      (add_zero _))

lemma rawCycleMap_leftAugmentation :
    rawCycleMap ≫ (F.projectiveResolutionBifunctorLeftTotalAugmentation P Q).f 1 =
      secondAugmentedMap ≫ (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).hom.f 1 := by
  let augmentation : B ⟶ secondTarget := F.projectiveResolutionBifunctorLeftAugmentation P Q
  let totalComponent : commonTotal.X 1 ⟶ (secondTarget.total shape).X 1 :=
    (HomologicalComplex₂.total.map augmentation shape).f 1
  let firstInclusion := B.ιTotal shape 1 0 1 rfl
  let secondInclusion := B.ιTotal shape 0 1 1 rfl
  let targetInclusion := secondTarget.ιTotal shape 0 1 1 rfl
  let otherInclusion := secondTarget.ιTotal shape 1 0 1 rfl
  let firstPart : integral ⟶ commonTotal.X 1 := firstTermMap 3 ≫ firstInclusion
  let secondPart : integral ⟶ commonTotal.X 1 := secondTermMap (-2) ≫ secondInclusion
  rw [F.projectiveResolutionBifunctorLeftSingleTotalIso_hom_f,
    F.projectiveResolutionBifunctorLeftTotalAugmentation_eq_native]
  change (firstPart + secondPart) ≫ totalComponent = secondAugmentedMap ≫ targetInclusion
  have hFirst : firstInclusion ≫ totalComponent = (augmentation.f 1).f 0 ≫ otherInclusion :=
    HomologicalComplex₂.ιTotal_map (K := B) (L := secondTarget) augmentation shape 1 0 1 rfl
  have hSecond : secondInclusion ≫ totalComponent = (augmentation.f 0).f 1 ≫ targetInclusion :=
    HomologicalComplex₂.ιTotal_map (K := B) (L := secondTarget) augmentation shape 0 1 1 rfl
  have hAugmentation : (augmentation.f 1).f 0 = 0 := by
    change ((F.projectiveResolutionBifunctorLeftAugmentation P Q).f 1).f 0 = 0
    rw [F.projectiveResolutionBifunctorLeftAugmentation_f_f, P.π_f_succ 0, Functor.map_zero]
    exact Limits.zero_app _ _ (Q.complex.X 0)
  have hValue : secondTermMap (-2) ≫ (augmentation.f 0).f 1 = secondAugmentedMap := by
    have hMap : (augmentation.f 0).f 1 = (F.map (quotientMap 6)).app (Q.complex.X 1) :=
      (F.projectiveResolutionBifunctorLeftAugmentation_f_f P Q 0 1).trans
        (congrArg (fun f => (F.map f).app (Q.complex.X 1)) (resolution_augmentation 6 (by decide)))
    exact (congrArg (fun f => secondTermMap (-2) ≫ f) hMap).trans (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      rfl)
  have hZ : firstPart ≫ totalComponent = 0 := by
    have hKilled : firstInclusion ≫ totalComponent = 0 :=
      (hFirst.trans (congrArg (fun f => f ≫ otherInclusion) hAugmentation)).trans
        (Limits.HasZeroMorphisms.zero_comp _ otherInclusion)
    change (firstTermMap 3 ≫ firstInclusion) ≫ totalComponent = 0
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => firstTermMap 3 ≫ f) hKilled).trans
        (Limits.HasZeroMorphisms.comp_zero (firstTermMap 3) ((secondTarget.total shape).X 1)))
  have hR : secondPart ≫ totalComponent = secondAugmentedMap ≫ targetInclusion := by
    change (secondTermMap (-2) ≫ secondInclusion) ≫ totalComponent = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => secondTermMap (-2) ≫ f) hSecond).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ targetInclusion) hValue)))
  exact (Preadditive.add_comp integral (commonTotal.X 1) ((secondTarget.total shape).X 1)
    firstPart secondPart totalComponent).trans
    ((congrArg₂ (fun f g : integral ⟶ (secondTarget.total shape).X 1 => f + g) hZ hR).trans
      (zero_add _))

lemma rawCycleMap_firstProjection : rawCycleMap ≫ firstProjection.f 1 = firstAugmentedMap := by
  have h : (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).hom.f 1 ≫
      (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).inv.f 1 = 𝟙 (firstComplex.X 1) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom
        (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).hom_inv_id 1
  calc
    _ = (rawCycleMap ≫ (F.projectiveResolutionBifunctorRightTotalAugmentation P Q).f 1) ≫
        (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).inv.f 1 :=
      (Category.assoc _ _ _).symm
    _ = (firstAugmentedMap ≫
        (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).hom.f 1) ≫
          (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).inv.f 1 :=
      congrArg (fun f => f ≫ (F.projectiveResolutionBifunctorRightSingleTotalIso P Q).inv.f 1)
        rawCycleMap_rightAugmentation
    _ = _ := by rw [Category.assoc, h, Category.comp_id]

lemma rawCycleMap_secondProjection : rawCycleMap ≫ secondProjection.f 1 = secondAugmentedMap := by
  have h : (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).hom.f 1 ≫
      (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).inv.f 1 = 𝟙 (secondComplex.X 1) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom
        (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).hom_inv_id 1
  calc
    _ = (rawCycleMap ≫ (F.projectiveResolutionBifunctorLeftTotalAugmentation P Q).f 1) ≫
        (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).inv.f 1 :=
      (Category.assoc _ _ _).symm
    _ = (secondAugmentedMap ≫
        (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).hom.f 1) ≫
          (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).inv.f 1 :=
      congrArg (fun f => f ≫ (F.projectiveResolutionBifunctorLeftSingleTotalIso P Q).inv.f 1)
        rawCycleMap_leftAugmentation
    _ = _ := by rw [Category.assoc, h, Category.comp_id]

def firstCoefficientReader : firstComplex.X 1 ⟶ residue 9 :=
  ModuleCat.ofHom ((TensorProduct.lid ℤ (ZMod 9)).toLinearMap)

def secondCoefficientReader : secondComplex.X 1 ⟶ residue 6 :=
  ModuleCat.ofHom ((TensorProduct.rid ℤ (ZMod 6)).toLinearMap)

def firstDegreeReader : commonTotal.X 1 ⟶ residue 9 := firstProjection.f 1 ≫ firstCoefficientReader
def secondDegreeReader : commonTotal.X 1 ⟶ residue 6 :=
  secondProjection.f 1 ≫ secondCoefficientReader

theorem rawCycle_first_read : firstDegreeReader (rawCycleMap (1 : ℤ)) = 3 := by
  change (rawCycleMap ≫ firstProjection.f 1 ≫ firstCoefficientReader) (1 : ℤ) = 3
  rw [← Category.assoc, rawCycleMap_firstProjection]
  change (TensorProduct.lid ℤ (ZMod 9)) ((3 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 9)) = 3
  simpa only [TensorProduct.lid_tmul] using
    (by decide : (3 : ℤ) • (1 : ZMod 9) = 3)

theorem rawCycle_second_read : secondDegreeReader (rawCycleMap (1 : ℤ)) = 4 := by
  change (rawCycleMap ≫ secondProjection.f 1 ≫ secondCoefficientReader) (1 : ℤ) = 4
  rw [← Category.assoc, rawCycleMap_secondProjection]
  change (TensorProduct.rid ℤ (ZMod 6)) ((-2 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)) = 4
  simpa only [TensorProduct.rid_tmul] using
    (by decide : (1 : ℤ) • (-2 : ZMod 6) = 4)

theorem rawCycle_wrong_sign : secondDegreeReader (rawCycleMap (1 : ℤ)) ≠ 2 := by
  rw [rawCycle_second_read]
  decide

lemma firstComplex_d_two : firstComplex.d 2 1 = 0 := by
  change (F.flip.obj (residue 9)).map (P.complex.d 2 1) = 0
  rw [resolution_d_succ, Functor.map_zero]

lemma secondComplex_d_two : secondComplex.d 2 1 = 0 := by
  change (F.obj (residue 6)).map (Q.complex.d 2 1) = 0
  rw [resolution_d_succ, Functor.map_zero]

lemma firstDegreeReader_boundary : commonTotal.d 2 1 ≫ firstDegreeReader = 0 := by
  unfold firstDegreeReader
  rw [← Category.assoc, ← firstProjection.comm 2 1, Category.assoc,
    firstComplex_d_two, zero_comp, comp_zero]

lemma secondDegreeReader_boundary : commonTotal.d 2 1 ≫ secondDegreeReader = 0 := by
  unfold secondDegreeReader
  rw [← Category.assoc, ← secondProjection.comm 2 1, Category.assoc,
    secondComplex_d_two, zero_comp, comp_zero]

/-- The first augmentation reader descends through the original homology projection. -/
def firstHomologyReader : commonTotal.homology 1 ⟶ residue 9 :=
  commonTotal.homologyι 1 ≫ commonTotal.descOpcycles firstDegreeReader 2
    (shape.prev_eq' (show shape.Rel 2 1 from rfl)) firstDegreeReader_boundary

/-- The second augmentation reader descends through the original homology projection. -/
def secondHomologyReader : commonTotal.homology 1 ⟶ residue 6 :=
  commonTotal.homologyι 1 ≫ commonTotal.descOpcycles secondDegreeReader 2
    (shape.prev_eq' (show shape.Rel 2 1 from rfl)) secondDegreeReader_boundary

lemma commonClassMap_firstHomologyReader :
    commonClassMap ≫ firstHomologyReader = rawCycleMap ≫ firstDegreeReader := by
  simp only [commonClassMap, firstHomologyReader, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, commonCycleMap,
    HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.p_descOpcycles]

lemma commonClassMap_secondHomologyReader :
    commonClassMap ≫ secondHomologyReader = rawCycleMap ≫ secondDegreeReader := by
  simp only [commonClassMap, secondHomologyReader, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, commonCycleMap,
    HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.p_descOpcycles]

theorem commonClass_first_read : firstHomologyReader commonClass = 3 := by
  change (commonClassMap ≫ firstHomologyReader) (1 : ℤ) = 3
  rw [commonClassMap_firstHomologyReader]
  exact rawCycle_first_read

theorem commonClass_second_read : secondHomologyReader commonClass = 4 := by
  change (commonClassMap ≫ secondHomologyReader) (1 : ℤ) = 4
  rw [commonClassMap_secondHomologyReader]
  exact rawCycle_second_read

theorem commonClass_ne_zero : commonClass ≠ 0 := by
  intro h
  have hz : (3 : ZMod 9) = 0 := by
    rw [← commonClass_first_read, h, map_zero]
  exact (by decide : (3 : ZMod 9) ≠ 0) hz

theorem commonClass_wrong_sign : secondHomologyReader commonClass ≠ 2 := by
  rw [commonClass_second_read]
  decide

end MathlibExtTest.DerivedBifunctor.IntegerSixNine
