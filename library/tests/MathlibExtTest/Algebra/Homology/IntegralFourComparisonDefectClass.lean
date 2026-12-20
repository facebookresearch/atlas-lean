/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.IntegralFourComparisonDefectData

/-!
# A nonzero defect class and its original coefficient transports

The doubled unit tensor is killed by the mapped outgoing map. Its actual cycle
and homology classes therefore give a cokernel-defect class. Native descents
read this class as two in ℤ/4, so it is nonzero. Coefficient two kills it and
coefficient three fixes it, although the latter is not the original identity
transformation. The same doubled tensor proves the coefficient functor fails
to preserve the original monomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits
open scoped TensorProduct

namespace MathlibExtTest.HomologyComparisonIntegralFour

open CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.HomologyComparisonDefect

/-- The original doubled unit tensor is a concrete map from the cyclic coefficient object. -/
def twoTensorMap : fourObject ⟶ F.obj Z := unitTensor + unitTensor

/-- The original doubled tensor has actual readout two at the original unit. -/
lemma twoTensorMap_detected : tensorReadout (twoTensorMap (1 : R)) = 2 := by
  change tensorReadout.hom (unitTensor (1 : R) + unitTensor 1) = 2
  rw [tensorReadout.hom.map_add, tensorReadout_unitTensor, tensorReadout_unitTensor]
  norm_num

/-- The original doubled unit tensor is not the zero map. -/
lemma twoTensorMap_ne_zero : twoTensorMap ≠ 0 := by
  intro h
  have hv := congrArg (fun f : fourObject ⟶ F.obj Z => tensorReadout (f (1 : R))) h
  rw [twoTensorMap_detected] at hv
  change (2 : R) = tensorReadout.hom 0 at hv
  rw [tensorReadout.hom.map_zero] at hv
  norm_num at hv

/-- Multiplication by two kills the original doubled unit tensor. -/
lemma twoTensorMap_comp_g : twoTensorMap ≫ mappedRow.g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  rw [mappedRow_g_twice]
  change (unitTensor.hom r + unitTensor.hom r) +
    (unitTensor.hom r + unitTensor.hom r) = 0
  rw [← unitTensor.hom.map_add, ← unitTensor.hom.map_add, ← unitTensor.hom.map_add]
  have hr : (r + r) + (r + r) = 0 := by
    have h : (4 : R) = 0 := by decide
    have he : (r + r) + (r + r) = (4 : R) * r := by ring
    rw [he, h, zero_mul]
  rw [hr, unitTensor.hom.map_zero]

/-- The native cycle kernel supplies the actual lift of the doubled tensor. -/
def cycleTwo : fourObject ⟶ mappedRow.cycles :=
  mappedRow.cyclesIsKernel.lift (KernelFork.ofι twoTensorMap twoTensorMap_comp_g)

/-- The actual native cycle lift retains the original doubled tensor map. -/
@[reassoc (attr := simp)]
lemma cycleTwo_i : cycleTwo ≫ mappedRow.iCycles = twoTensorMap := by
  simpa only [cycleTwo] using
    mappedRow.cyclesIsKernel.fac (KernelFork.ofι twoTensorMap twoTensorMap_comp_g)
      WalkingParallelPair.zero

/-- The original cycle lift gives its actual homology class. -/
def homologyTwo : fourObject ⟶ mappedRow.homology := cycleTwo ≫ mappedRow.homologyπ

/-- Zero incoming boundary allows the native homology descent of cycle inclusion. -/
def homologyToMiddle : mappedRow.homology ⟶ mappedRow.X₂ :=
  mappedRow.descHomology mappedRow.iCycles (by rw [mappedRow.toCycles_i, mappedRow_f_zero])

/-- The native homology descent retains the actual cycle inclusion. -/
@[reassoc (attr := simp)]
lemma homologyπ_toMiddle : mappedRow.homologyπ ≫ homologyToMiddle = mappedRow.iCycles :=
  mappedRow.π_descHomology _ _

/-- The actual homology class still reads as the original doubled tensor. -/
@[reassoc (attr := simp)]
lemma homologyTwo_toMiddle : homologyTwo ≫ homologyToMiddle = twoTensorMap := by
  rw [homologyTwo, Category.assoc, homologyπ_toMiddle, cycleTwo_i]

/-- The actual original-homology source is zero, so this native cokernel descent is defined. -/
def cokernelToMiddle : cokernelObj F sourceRow ⟶ mappedRow.X₂ :=
  cokernel.desc (homologyCokernelComparison sourceRow F) homologyToMiddle
    (mappedSourceHomology_isZero.eq_of_src _ _)

/-- The comparison cokernel descent retains the original mapped-row homology map. -/
@[reassoc (attr := simp)]
lemma cokernelπ_toMiddle :
    cokernel.π (homologyCokernelComparison sourceRow F) ≫ cokernelToMiddle = homologyToMiddle :=
  cokernel.π_desc _ _ _

/-- The original homology class determines an actual cokernel-defect class. -/
def defectTwo : fourObject ⟶ cokernelObj F sourceRow :=
  homologyTwo ≫ cokernel.π (homologyCokernelComparison sourceRow F)

/-- The actual defect class is still read as the original doubled tensor map. -/
@[reassoc (attr := simp)]
lemma defectTwo_toMiddle : defectTwo ≫ cokernelToMiddle = twoTensorMap := by
  rw [defectTwo, Category.assoc, cokernelπ_toMiddle, homologyTwo_toMiddle]

/-- Tensor readout detects the actual defect class as two at the original unit. -/
lemma defectTwo_detected : tensorReadout (cokernelToMiddle (defectTwo (1 : R))) = 2 := by
  have h := congrArg (fun f : fourObject ⟶ mappedRow.X₂ => tensorReadout (f (1 : R)))
    defectTwo_toMiddle
  change tensorReadout (cokernelToMiddle (defectTwo (1 : R))) =
    tensorReadout (twoTensorMap (1 : R)) at h
  exact h.trans twoTensorMap_detected

/-- The constructed actual defect class is nonzero. -/
lemma defectTwo_ne_zero : defectTwo ≠ 0 := by
  intro h
  have hmap := defectTwo_toMiddle
  rw [h, zero_comp] at hmap
  exact twoTensorMap_ne_zero hmap.symm

/-- Original coefficient two kills the nonzero actual defect class. -/
lemma defectTwo_coefficient_two :
    defectTwo ≫ coefficientCokernel F F sourceRow twiceCoefficient = 0 := by
  rw [cokernel_twice_zero, comp_zero]

/-- Original coefficient three fixes that same actual defect class. -/
lemma defectTwo_coefficient_three :
    defectTwo ≫ coefficientCokernel F F sourceRow thriceCoefficient = defectTwo := by
  rw [cokernel_thrice_identity, Category.comp_id]

/-- The coefficient-three transport is nonzero on the original actual defect class. -/
lemma defectTwo_coefficient_three_ne_zero :
    defectTwo ≫ coefficientCokernel F F sourceRow thriceCoefficient ≠ 0 := by
  rw [defectTwo_coefficient_three]
  exact defectTwo_ne_zero

/-- The original injective outgoing integer map loses monicity after actual tensoring. -/
lemma mapped_g_not_mono : ¬ Mono mappedRow.g := by
  intro h
  letI : Mono mappedRow.g := h
  apply twoTensorMap_ne_zero
  apply (cancel_mono mappedRow.g).1
  rw [twoTensorMap_comp_g, zero_comp]

/-- The original coefficient functor therefore fails to preserve finite limits. -/
lemma F_not_leftExact : ¬ PreservesFiniteLimits F := by
  intro h
  letI : PreservesFiniteLimits F := h
  apply mapped_g_not_mono
  change Mono (F.map sourceRow.g)
  infer_instance

end MathlibExtTest.HomologyComparisonIntegralFour
