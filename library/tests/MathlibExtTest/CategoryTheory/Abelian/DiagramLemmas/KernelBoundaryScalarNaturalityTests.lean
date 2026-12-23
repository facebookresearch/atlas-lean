/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.Abelian.DiagramLemmas.KernelBoundaryIntegerResidueTests
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelBoundaryImageQuotientNaturality
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompositeBoundaryQuotientNaturality

/-!
# Signed coefficient naturality of the integer/residue connecting obstruction

Integer scalars on the module arrows induce the kernel,
cokernel and image maps. Scalar two sends the detected image class from two
to four in ℤ/6, changing it without killing it. Scalar minus three kills
that image class, while its action on the grade still has the
nonzero modulo-two readout one. The grade comparison retains the original
projection from the free presentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.KernelCompositeBoundaryQuotient KernelBoundaryIntegerResidueTests

namespace KernelBoundaryScalarNaturalityTests

def coefficientX (n : ℤ) : X ⟶ X := n • 𝟙 X
def coefficientY (n : ℤ) : Y ⟶ Y := n • 𝟙 Y
theorem first_square (n : ℤ) : f ≫ coefficientY n = coefficientX n ≫ f := by
  simp only [coefficientX, coefficientY, comp_zsmul, zsmul_comp,
    Category.comp_id, Category.id_comp]
theorem second_square (n : ℤ) : g 3 ≫ coefficientY n = coefficientY n ≫ g 3 := by
  simp only [coefficientY, comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]
theorem composite_square (n : ℤ) :
    (f ≫ g 3) ≫ coefficientY n = coefficientX n ≫ (f ≫ g 3) := by
  simp only [coefficientX, coefficientY, comp_zsmul, zsmul_comp,
    Category.comp_id, Category.id_comp]

def kernelAction (n : ℤ) : kernel f ⟶ kernel f :=
  kernel.map f f (coefficientX n) (coefficientY n) (by exact first_square n)
def detectedAction (n : ℤ) : kernel (f ≫ g 3) ⟶ kernel (f ≫ g 3) :=
  kernel.map (f ≫ g 3) (f ≫ g 3) (coefficientX n) (coefficientY n)
    (by exact composite_square n)
def nextAction (n : ℤ) : kernel (g 3) ⟶ kernel (g 3) :=
  kernel.map (g 3) (g 3) (coefficientY n) (coefficientY n) (by exact second_square n)

theorem kernelAction_eq (n : ℤ) : kernelAction n = n • 𝟙 (kernel f) := by
  apply (cancel_mono (kernel.ι f)).1
  simp only [kernelAction, kernel.map, kernel.lift_ι, coefficientX,
    comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]
@[reassoc] theorem nextAction_ι (n : ℤ) :
    nextAction n ≫ kernel.ι (g 3) = kernel.ι (g 3) ≫ coefficientY n := by
  simp only [nextAction, kernel.map, kernel.lift_ι]

def obstructionAction (n : ℤ) : cokernel (inclusion f (g 3)) ⟶
    cokernel (inclusion f (g 3)) :=
  cokernel.map (inclusion f (g 3)) (inclusion f (g 3))
    (kernelAction n) (detectedAction n) (by
      exact inclusion_naturality f (g 3) f (g 3)
        (coefficientX n) (coefficientY n) (coefficientY n) (first_square n) (second_square n))

private theorem scalarBoundary_square (n : ℤ) : boundary ≫
    CategoryTheory.KernelCompositeBoundaryQuotient.firstKernelMap
      f f (coefficientX n) (coefficientY n) (first_square n) = (n • 𝟙 Z) ≫ boundary := by
  change boundary ≫ kernelAction n = (n • 𝟙 Z) ≫ boundary
  rw [kernelAction_eq]
  simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]

def scalarSequenceMap (n : ℤ) : KernelBoundaryIntegerResidueTests.sequence 3 ⟶
    KernelBoundaryIntegerResidueTests.sequence 3 :=
  CategoryTheory.KernelCompositeBoundaryQuotient.sequenceMap f (g 3) f (g 3)
    (coefficientX n) (coefficientY n) (coefficientY n) (first_square n) (second_square n)
    boundary boundary (n • 𝟙 Z) (by exact scalarBoundary_square n)
@[simp] theorem scalarSequenceMap_τ₃ (n : ℤ) : (scalarSequenceMap n).τ₃ = obstructionAction n := rfl

def scalarImageSequenceMap (n : ℤ) :
    CategoryTheory.KernelCompositeBoundaryQuotient.imageSequence f (g 3) boundary ⟶
      CategoryTheory.KernelCompositeBoundaryQuotient.imageSequence f (g 3) boundary :=
  CategoryTheory.KernelCompositeBoundaryQuotient.imageSequenceMap f (g 3) f (g 3)
    (coefficientX n) (coefficientY n) (coefficientY n) (first_square n) (second_square n)
    boundary boundary (n • 𝟙 Z) (by exact scalarBoundary_square n)

@[reassoc] theorem obstructionAction_naturality (n : ℤ) :
    obstructionAction n ≫ obstructionInclusion f (g 3) =
      obstructionInclusion f (g 3) ≫ nextAction n :=
  obstructionInclusion_naturality f (g 3) f (g 3)
    (coefficientX n) (coefficientY n) (coefficientY n) (first_square n) (second_square n)

def connectingSquare (n : ℤ) : Arrow.mk (connecting f (g 3)) ⟶
    Arrow.mk (connecting f (g 3)) :=
  Arrow.homMk' (detectedAction n) (nextAction n) (by
    exact (connecting_naturality f (g 3) f (g 3)
      (coefficientX n) (coefficientY n) (coefficientY n) (first_square n) (second_square n)).symm)
def imageAction (n : ℤ) : image (connecting f (g 3)) ⟶ image (connecting f (g 3)) :=
  image.map (connectingSquare n)
@[simp] theorem scalarImageSequenceMap_τ₃ (n : ℤ) :
    (scalarImageSequenceMap n).τ₃ = imageAction n := rfl
@[reassoc] theorem imageAction_ι (n : ℤ) : imageAction n ≫ image.ι (connecting f (g 3)) =
    image.ι (connecting f (g 3)) ≫ nextAction n := by
  simpa [imageAction, connectingSquare] using image.map_ι (connectingSquare n)
@[reassoc] theorem obstructionImageIso_naturality (n : ℤ) :
    obstructionAction n ≫ (obstructionImageIso f (g 3)).hom =
      (obstructionImageIso f (g 3)).hom ≫ imageAction n := by
  have h := CategoryTheory.KernelCompositeBoundaryQuotient.obstructionImageIso_naturality
    f (g 3) f (g 3) (coefficientX n) (coefficientY n) (coefficientY n)
    (first_square n) (second_square n)
  simpa only [obstructionAction, imageAction, connectingSquare,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusionQuotientMap,
    CategoryTheory.KernelCompositeBoundaryQuotient.restrictedImageMap,
    CategoryTheory.KernelCompositeBoundaryQuotient.firstKernelMap,
    CategoryTheory.KernelCompositeBoundaryQuotient.middleKernelMap,
    CategoryTheory.KernelCompositeBoundaryQuotient.lastKernelMap,
    CategoryTheory.KernelBoundaryImageQuotient.connectingKernelMap,
    CategoryTheory.KernelBoundaryImageQuotient.targetImageMap,
    CategoryTheory.KernelBoundaryImageQuotient.targetImageSquare,
    kernelAction, detectedAction, nextAction] using h
def detector : image (connecting f (g 3)) ⟶ Y :=
  image.ι (connecting f (g 3)) ≫ kernel.ι (g 3)

theorem detector_action (n : ℤ) : detector.hom ((imageAction n).hom imageClass) =
    (n : ZMod 6) * 2 := by
  have h := ConcreteCategory.congr_hom (imageAction_ι n) imageClass
  have hk := ConcreteCategory.congr_hom (nextAction_ι n)
    ((image.ι (connecting f (g 3))).hom imageClass)
  change (image.ι (connecting f (g 3))).hom ((imageAction n).hom imageClass) =
    (nextAction n).hom ((image.ι (connecting f (g 3))).hom imageClass) at h
  change (kernel.ι (g 3)).hom
    ((nextAction n).hom ((image.ι (connecting f (g 3))).hom imageClass)) =
    (coefficientY n).hom
      ((kernel.ι (g 3)).hom ((image.ι (connecting f (g 3))).hom imageClass)) at hk
  exact (congrArg (kernel.ι (g 3)).hom h).trans
    (hk.trans ((congrArg (coefficientY n).hom imageClass_read).trans
      (by simp [coefficientY, zsmul_eq_mul])))
theorem detector_two : detector.hom ((imageAction 2).hom imageClass) = (4 : ZMod 6) := by
  rw [detector_action]
  norm_num
theorem image_two_ne_zero : (imageAction 2).hom imageClass ≠ 0 := by
  intro h
  have hh := detector_two
  rw [h, map_zero] at hh
  exact (by decide : (0 : ZMod 6) ≠ 4) hh
theorem image_two_changes : (imageAction 2).hom imageClass ≠ imageClass := by
  intro h
  have hh := detector_two
  rw [h] at hh
  have ho : detector.hom imageClass = (2 : ZMod 6) := imageClass_read
  rw [ho] at hh
  exact (by decide : (2 : ZMod 6) ≠ 4) hh
theorem detector_neg_three : detector.hom ((imageAction (-3)).hom imageClass) = 0 := by
  rw [detector_action]
  exact (by decide : ((-3 : ℤ) : ZMod 6) * 2 = 0)
theorem image_neg_three_zero : (imageAction (-3)).hom imageClass = 0 := by
  letI : Mono detector := by dsimp only [detector]; infer_instance
  apply (ModuleCat.mono_iff_injective detector).mp inferInstance
  rw [detector_neg_three, map_zero]

def sourceAction (n : ℤ) : cokernel boundary ⟶ cokernel boundary :=
  cokernel.map boundary boundary (n • 𝟙 Z) (kernelAction n) (by
    rw [kernelAction_eq]
    simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp])
@[simp] theorem scalarSequenceMap_τ₁ (n : ℤ) : (scalarSequenceMap n).τ₁ = sourceAction n := rfl
theorem sourceAction_eq (n : ℤ) : sourceAction n = n • 𝟙 (cokernel boundary) := by
  apply (cancel_epi (cokernel.π boundary)).1
  simp only [sourceAction, cokernel.map, cokernel.π_desc, kernelAction_eq,
    comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]
def gradeAction (n : ℤ) : grade ⟶ grade := n • 𝟙 grade
@[reassoc] theorem grade_naturality (n : ℤ) : sourceAction n ≫ gradeIso.hom =
    gradeIso.hom ≫ gradeAction n := by
  have h := CategoryTheory.KernelBoundaryImageQuotient.imageIso_naturality
    a r f ar_zero rf_zero x ar_exact rf_exact t xt_zero xt_exact
    a r f ar_zero rf_zero x ar_exact rf_exact t xt_zero xt_exact
    (n • 𝟙 Z) (n • 𝟙 P) (coefficientX n) (coefficientY n) (n • 𝟙 Z) (n • 𝟙 H)
    (by simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp])
    (by simp only [coefficientX, comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp])
    (first_square n)
    (by simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp])
    (by simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp])
  simpa only [CategoryTheory.KernelBoundaryImageQuotient.commonBoundaryMap,
    CategoryTheory.KernelBoundaryImageQuotient.connectingKernelMap,
    CategoryTheory.KernelBoundaryImageQuotient.imageGradeMap_scalar,
    sourceAction, kernelAction, coefficientX, coefficientY, u, boundary, gradeIso,
    gradeAction] using h

@[reassoc] theorem original_grade_projection :
    u ≫ cokernel.π boundary ≫ gradeIso.hom = factorThruImage t ≫ cokernel.π (imageCompMap a t) := by
  simpa only [u, boundary, gradeIso, CategoryTheory.KernelBoundaryImageQuotient.projection,
    CategoryTheory.KernelBoundaryImageQuotient.cycleProjection, Category.assoc] using
    CategoryTheory.KernelBoundaryImageQuotient.projection_imageIso_hom
      a r f ar_zero rf_zero x ar_exact rf_exact t xt_zero xt_exact
@[reassoc] theorem signed_grade_projection (n : ℤ) :
    (n • 𝟙 P) ≫ u ≫ cokernel.π boundary ≫ gradeIso.hom =
      factorThruImage t ≫ cokernel.π (imageCompMap a t) ≫ gradeAction n := by
  rw [original_grade_projection]
  simp only [gradeAction, comp_zsmul, zsmul_comp,
    Category.comp_id, Category.id_comp, Category.assoc]
theorem grade_scalar_read (n : ℤ) : gradeRead.hom ((gradeAction n).hom gradeClass) =
    (n : ZMod 2) := by
  change gradeRead.hom (n • gradeClass) = (n : ZMod 2)
  calc
    gradeRead.hom (n • gradeClass) = n • gradeRead.hom gradeClass :=
      map_zsmul gradeRead.hom.toAddMonoidHom n gradeClass
    _ = (n : ZMod 2) := by
      rw [gradeClass_read]
      change n • (1 : ZMod 2) = (n : ZMod 2)
      rw [zsmul_eq_mul, mul_one]
theorem grade_neg_three_read : gradeRead.hom ((gradeAction (-3)).hom gradeClass) = 1 := by
  rw [grade_scalar_read]
  exact (by decide : ((-3 : ℤ) : ZMod 2) = 1)
theorem grade_neg_three_ne_zero : (gradeAction (-3)).hom gradeClass ≠ 0 := by
  intro h
  have hh := grade_neg_three_read
  rw [h, map_zero] at hh
  exact (by decide : (0 : ZMod 2) ≠ 1) hh

@[reassoc] theorem scalarSequence_restrictedImage (n : ℤ) :
    (KernelBoundaryIntegerResidueTests.sequence 3).g ≫ (obstructionImageIso f (g 3)).hom ≫
        imageAction n = (scalarSequenceMap n).τ₂ ≫
      (KernelBoundaryIntegerResidueTests.sequence 3).g ≫ (obstructionImageIso f (g 3)).hom := by
  have h := CategoryTheory.KernelCompositeBoundaryQuotient.sequenceMap_restrictedImage
    f (g 3) f (g 3) (coefficientX n) (coefficientY n) (coefficientY n)
    (first_square n) (second_square n) boundary boundary (n • 𝟙 Z)
    (by exact scalarBoundary_square n)
  simpa only [scalarSequenceMap, imageAction, connectingSquare,
    CategoryTheory.KernelCompositeBoundaryQuotient.restrictedImageMap,
    CategoryTheory.KernelCompositeBoundaryQuotient.middleKernelMap,
    CategoryTheory.KernelCompositeBoundaryQuotient.lastKernelMap,
    CategoryTheory.KernelBoundaryImageQuotient.connectingKernelMap,
    CategoryTheory.KernelBoundaryImageQuotient.targetImageMap,
    CategoryTheory.KernelBoundaryImageQuotient.targetImageSquare,
    detectedAction, nextAction] using h

end KernelBoundaryScalarNaturalityTests
