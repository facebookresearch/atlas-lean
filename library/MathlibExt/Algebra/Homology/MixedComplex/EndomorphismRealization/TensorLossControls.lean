/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.IntegralTensorCoordinates
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesCoefficients

/-!
# Integral matrix controls for joint cycles and representative obstruction

The original Jordan and doubled-identity maps are injective, so their original
joint-cycle inclusions are zero. Tensoring creates nonzero target joint cycles,
while the raw joint-cycle coefficient comparison is zero and not epi. These
controls distinguish that failure from the unit-induced representative
obstruction: Jordan kills the first nonzero source obstruction and retains
the second, whereas twice the identity kills the entire obstruction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MixedComplex.EndomorphismRealization.TensorLossControls

open IntegralMatrices IntegralTensorCoordinates

/-- A vector killed by the actual coefficient operator lifts to a target joint cycle. -/
def targetJointPoint (d : V ⟶ V) (x : F.obj V) (hx : F.map d x = 0) :
    jointCycles (F.mapMixedComplex.obj (mixed V d)) 0 :=
  (zeroJointKernelIso (F.mapMixedComplex.obj (mixed V d))).hom
    ((ModuleCat.kernelIsoKer ((F.mapMixedComplex.obj (mixed V d)).B 0)).inv
      (⟨x, by change F.map d x = 0; exact hx⟩ :
        ((F.mapMixedComplex.obj (mixed V d)).B 0).hom.ker))

/-- The target joint-cycle point retains its original coefficient vector. -/
lemma targetJointPoint_value (d : V ⟶ V) (x : F.obj V) (hx : F.map d x = 0) :
    kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj (mixed V d)) 0)
      (targetJointPoint d x hx) = x := by
  have h := congrArg
    (fun f => f ((ModuleCat.kernelIsoKer
      ((F.mapMixedComplex.obj (mixed V d)).B 0)).inv
        (⟨x, by change F.map d x = 0; exact hx⟩ :
          ((F.mapMixedComplex.obj (mixed V d)).B 0).hom.ker)))
    (zeroJointKernelIso_hom_ι (F.mapMixedComplex.obj (mixed V d)))
  have hk := congrArg
    (fun f => f (⟨x, by change F.map d x = 0; exact hx⟩ :
      ((F.mapMixedComplex.obj (mixed V d)).B 0).hom.ker))
    (ModuleCat.kernelIsoKer_inv_kernel_ι ((F.mapMixedComplex.obj (mixed V d)).B 0))
  exact h.trans hk

/-- A nonzero killed coefficient vector gives a nonzero target joint cycle. -/
lemma targetJointPoint_ne_zero (d : V ⟶ V) (x : F.obj V)
    (hx : F.map d x = 0) (hn : x ≠ 0) : targetJointPoint d x hx ≠ 0 := by
  intro h
  have hv := targetJointPoint_value d x hx
  rw [h, map_zero] at hv
  exact hn hv.symm

/-- The raw joint-cycle comparison is zero when the original endomorphism is monic. -/
lemma jointComparison_zero_of_mono (d : V ⟶ V) [Mono d] :
    jointCyclesCoefficientComparison F (mixed V d) 0 = 0 := by
  have hι : kernel.ι (jointCyclesArrow (mixed V d) 0) = 0 := by
    rw [← jointKernelZeroIso_hom_ι, kernel_ι_eq_zero_of_mono, comp_zero]
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj (mixed V d)) 0))).1
  rw [jointCyclesCoefficientComparison_ι, hι, F.map_zero, zero_comp]

/-- A nonzero coefficient-kernel vector makes this zero comparison fail to be epi. -/
lemma jointComparison_not_epi_of_mono (d : V ⟶ V) [Mono d]
    (x : F.obj V) (hx : F.map d x = 0) (hn : x ≠ 0) :
    ¬ Epi (jointCyclesCoefficientComparison F (mixed V d) 0) := by
  intro h
  have hs := (ModuleCat.epi_iff_surjective _).mp h
  obtain ⟨z, hz⟩ := hs (targetJointPoint d x hx)
  rw [jointComparison_zero_of_mono] at hz
  change 0 = targetJointPoint d x hx at hz
  exact targetJointPoint_ne_zero d x hx hn hz.symm

/-- The first coefficient-unit vector is nonzero. -/
lemma unit_first_ne_zero : unit.app V first ≠ 0 := by
  intro h
  have hv := unit_identity_first_value
  rw [identity_apply, h, map_zero] at hv
  have h₁ := congrArg Prod.fst hv
  norm_num at h₁

/-- Jordan kills the first coefficient-unit vector under its actual tensor operator. -/
lemma tensor_jordan_unit_first_zero : F.map jordan (unit.app V first) = 0 := by
  have h := congrArg (fun f => f first) (unit_square F unit V jordan)
  change unit.app V (jordan first) = F.map jordan (unit.app V first) at h
  exact h.symm.trans unit_jordan_first_zero

/-- The actual Jordan coefficient complex has a nonzero joint cycle. -/
def jordanJointPoint : jointCycles (F.mapMixedComplex.obj (mixed V jordan)) 0 :=
  targetJointPoint jordan (unit.app V first) tensor_jordan_unit_first_zero

/-- The new Jordan target joint cycle is nonzero. -/
lemma jordanJointPoint_ne_zero : jordanJointPoint ≠ 0 :=
  targetJointPoint_ne_zero jordan (unit.app V first)
    tensor_jordan_unit_first_zero unit_first_ne_zero

/-- The Jordan raw joint-cycle coefficient comparison is zero. -/
lemma jordan_jointComparison_zero : jointCyclesCoefficientComparison F (mixed V jordan) 0 = 0 :=
  jointComparison_zero_of_mono jordan

/-- Despite the nonzero target joint cycle, the Jordan comparison is not epi. -/
lemma jordan_jointComparison_not_epi :
    ¬ Epi (jointCyclesCoefficientComparison F (mixed V jordan) 0) :=
  jointComparison_not_epi_of_mono jordan (unit.app V first)
    tensor_jordan_unit_first_zero unit_first_ne_zero

/-- The actual doubled-identity coefficient operator kills the first unit vector. -/
lemma tensor_twice_unit_first_zero : F.map twice (unit.app V first) = 0 := by
  rw [tensor_twice_zero]
  rfl

/-- Twice the identity also creates a nonzero target joint cycle. -/
def twiceJointPoint : jointCycles (F.mapMixedComplex.obj (mixed V twice)) 0 :=
  targetJointPoint twice (unit.app V first) tensor_twice_unit_first_zero

/-- The doubled-identity target joint cycle is nonzero. -/
lemma twiceJointPoint_ne_zero : twiceJointPoint ≠ 0 :=
  targetJointPoint_ne_zero twice (unit.app V first)
    tensor_twice_unit_first_zero unit_first_ne_zero

/-- The doubled-identity raw comparison is zero. -/
lemma twice_jointComparison_zero : jointCyclesCoefficientComparison F (mixed V twice) 0 = 0 :=
  jointComparison_zero_of_mono twice

/-- The doubled-identity raw comparison is not epi. -/
lemma twice_jointComparison_not_epi :
    ¬ Epi (jointCyclesCoefficientComparison F (mixed V twice) 0) :=
  jointComparison_not_epi_of_mono twice (unit.app V first)
    tensor_twice_unit_first_zero unit_first_ne_zero

/-- Jordan kills the first genuinely nonzero source representative obstruction. -/
lemma jordan_unit_obstruction_first_zero :
    transportedObstructionClass F unit V jordan first = 0 :=
  (transportedObstructionClass_eq_zero_iff F unit V jordan first).mpr
    unit_jordan_first_zero

/-- Jordan retains the second genuinely nonzero source representative obstruction. -/
lemma jordan_unit_obstruction_second_ne_zero :
    transportedObstructionClass F unit V jordan second ≠ 0 := by
  intro h
  exact unit_jordan_second_ne_zero
    ((transportedObstructionClass_eq_zero_iff F unit V jordan second).mp h)

/-- The Jordan unit-obstruction map is nonzero even though its raw joint comparison is zero. -/
lemma jordan_unit_defectMap_ne_zero :
    coefficientUnitDefectMap F unit (mixed V jordan) 0 ≠ 0 := by
  intro h
  have hv := congrArg (fun f => f (obstructionClass V jordan second)) h
  change transportedObstructionClass F unit V jordan second = 0 at hv
  exact jordan_unit_obstruction_second_ne_zero hv

/-- Twice the identity is killed after the actual coefficient unit as an operator. -/
lemma twice_comp_unit_zero : twice ≫ unit.app V = 0 := by
  rw [unit_square F unit V twice, tensor_twice_zero, comp_zero]

/-- The doubled-identity unit kills the entire representative-obstruction map. -/
lemma twice_unit_defectMap_zero : coefficientUnitDefectMap F unit (mixed V twice) 0 = 0 :=
  (coefficientUnitDefectMap_eq_zero_iff_operator F unit V twice).mpr twice_comp_unit_zero

/-- In particular its first nonzero source obstruction is killed. -/
lemma twice_unit_obstruction_first_zero :
    transportedObstructionClass F unit V twice first = 0 := by
  change coefficientUnitDefectMap F unit (mixed V twice) 0
    (obstructionClass V twice first) = 0
  rw [twice_unit_defectMap_zero]
  rfl

end MixedComplex.EndomorphismRealization.TensorLossControls
