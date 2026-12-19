/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelElements
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelIntegerCoefficients
public import MathlibExtTest.LinearAlgebra.FilteredCompositionIntegerDiagonal

/-!
# Nonzero points in the actual integer composition cokernel

For first-coordinate inclusion followed by first projection, the first
filtered map is strict and its obstruction is zero. The actual comparison
cokernel therefore identifies with the composite obstruction, whose existing
integer readout detects the class of one. Doubling is injective on this
chosen cokernel. Tensoring it with ZMod 2 kills a nonzero pure tensor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap
open FilteredCompositionIntegerDiagonal
open scoped TensorProduct

namespace FilteredCompositionCokernelInteger

/-- The original composition-obstruction comparison as a module morphism. -/
abbrev comparison := ModuleCat.ofHom
  (first.compositionObstructionMap second sourceFiltration diagonal targetFiltration
    second_compatible)

/-- The native chosen cokernel of that comparison. -/
abbrev chosenCokernel : ModuleCat ℤ := cokernel comparison

/-- Strictness of the first factor makes the original comparison map zero. -/
lemma comparison_eq_zero : comparison = 0 := by
  letI : Subsingleton (first.StrictnessObstruction sourceFiltration diagonal) :=
    (first.isStrictAt_iff_subsingleton_obstruction sourceFiltration diagonal
      first_compatible).mp first_strict
  have h : IsZero (ModuleCat.of ℤ
      (first.StrictnessObstruction sourceFiltration diagonal)) :=
    ModuleCat.isZero_of_subsingleton _
  exact h.eq_of_src _ _

/-- The native zero-map cokernel is the original composite obstruction. -/
def cokernelObstructionIso : chosenCokernel ≅ ModuleCat.of ℤ obstruction :=
  cokernelIsoOfEq comparison_eq_zero ≪≫ cokernelZeroIsoTarget

/-- The zero-map identification retains the native cokernel projection. -/
@[reassoc]
lemma cokernelObstructionIso_π :
    cokernel.π comparison ≫ cokernelObstructionIso.hom = 𝟙 _ := by
  simp only [cokernelObstructionIso, Iso.trans_hom, ← Category.assoc,
    π_comp_cokernelIsoOfEq_hom, cokernelZeroIsoTarget_hom, cokernel.π_desc]

/-- The chosen cokernel has the existing integer coordinate readout. -/
def cokernelIntegerIso : chosenCokernel ≅ ModuleCat.of ℤ ℤ :=
  cokernelObstructionIso ≪≫ obstructionEquiv.toModuleIso

/-- The integer coordinate is the original obstruction readout after projection. -/
@[reassoc]
lemma cokernelIntegerIso_π :
    cokernel.π comparison ≫ cokernelIntegerIso.hom = ModuleCat.ofHom readout := by
  rw [cokernelIntegerIso, Iso.trans_hom, ← Category.assoc,
    cokernelObstructionIso_π, Category.id_comp]
  rfl

/-- The actual chosen-cokernel point represented by the original integer witness. -/
def chosenWitness : chosenCokernel := cokernel.π comparison witness

/-- The chosen point has integer coordinate one. -/
lemma chosenWitness_coordinate : cokernelIntegerIso.hom chosenWitness = (1 : ℤ) := by
  have h := congrArg
    (fun k : ModuleCat.of ℤ obstruction ⟶ ModuleCat.of ℤ ℤ => k witness)
    cokernelIntegerIso_π
  change cokernelIntegerIso.hom chosenWitness = readout witness at h
  exact h.trans readout_witness

/-- The chosen point is nonzero in the native cokernel object. -/
lemma chosenWitness_ne_zero : chosenWitness ≠ 0 := by
  intro h
  have hx := chosenWitness_coordinate
  rw [h, map_zero] at hx
  norm_num at hx

/-- Doubling on the actual chosen comparison cokernel. -/
def chosenDouble : chosenCokernel →ₗ[ℤ] chosenCokernel := (2 : ℤ) • LinearMap.id

/-- Doubling is the original integer coefficient acting on the native cokernel. -/
lemma chosenDouble_is_integer_coefficient :
    first.compositionCokernelIntegerRepresentation second sourceFiltration diagonal
      targetFiltration first_compatible second_compatible 2 = chosenDouble := by
  apply LinearMap.ext
  intro x
  exact first.compositionCokernelIntegerRepresentation_apply second sourceFiltration diagonal
    targetFiltration first_compatible second_compatible 2 x

/-- The actual chosen-cokernel doubling map is injective. -/
lemma chosenDouble_injective : Function.Injective chosenDouble := by
  intro x y hxy
  apply cokernelIntegerIso.toLinearEquiv.injective
  have h := congrArg cokernelIntegerIso.hom hxy
  change cokernelIntegerIso.hom ((2 : ℤ) • x) =
    cokernelIntegerIso.hom ((2 : ℤ) • y) at h
  rw [map_smul, map_smul] at h
  change (2 : ℤ) * cokernelIntegerIso.hom x =
    2 * cokernelIntegerIso.hom y at h
  exact (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)) h

/-- The tensor of the chosen nonzero point with the nonzero ZMod 2 unit. -/
def chosenTensorWitness : chosenCokernel ⊗[ℤ] ZMod 2 :=
  chosenWitness ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The native tensor-unit readout after the actual integer coordinate map. -/
def chosenTensorReadout : chosenCokernel ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.lid ℤ (ZMod 2)).toLinearMap.comp
    (TensorProduct.map cokernelIntegerIso.toLinearEquiv.toLinearMap LinearMap.id)

/-- The tensor readout detects the unit of ZMod 2. -/
lemma chosenTensorReadout_witness : chosenTensorReadout chosenTensorWitness = 1 := by
  simp [chosenTensorReadout, chosenTensorWitness, TensorProduct.map_tmul,
    chosenWitness_coordinate]

/-- The chosen pure tensor is nonzero. -/
lemma chosenTensorWitness_ne_zero : chosenTensorWitness ≠ 0 := by
  intro h
  have hx := chosenTensorReadout_witness
  rw [h, map_zero] at hx
  norm_num at hx

/-- Tensoring the actual chosen-cokernel doubling map. -/
def chosenTensorDouble : chosenCokernel ⊗[ℤ] ZMod 2 →ₗ[ℤ]
    chosenCokernel ⊗[ℤ] ZMod 2 :=
  TensorProduct.map chosenDouble LinearMap.id

/-- Tensoring doubling kills the chosen nonzero pure tensor. -/
lemma chosenTensorDouble_witness : chosenTensorDouble chosenTensorWitness = 0 := by
  rw [chosenTensorDouble, chosenTensorWitness, TensorProduct.map_tmul, LinearMap.id_apply]
  change ((2 : ℤ) • chosenWitness) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  rw [TensorProduct.smul_tmul,
    show (2 : ℤ) • (1 : ZMod 2) = 0 by norm_num, TensorProduct.tmul_zero]

/-- Tensoring the original integer coefficient kills the same nonzero cokernel tensor. -/
lemma tensor_integer_coefficient_two_witness :
    TensorProduct.map
        (first.compositionCokernelIntegerRepresentation second sourceFiltration diagonal
          targetFiltration first_compatible second_compatible 2)
        LinearMap.id chosenTensorWitness = 0 := by
  rw [chosenDouble_is_integer_coefficient]
  exact chosenTensorDouble_witness

/-- The tensor image of the injective actual cokernel map is not injective. -/
lemma chosenTensorDouble_not_injective : ¬ Function.Injective chosenTensorDouble := by
  intro h
  apply chosenTensorWitness_ne_zero
  apply h
  rw [chosenTensorDouble_witness, map_zero]

/-- The coefficient module in the tensor control is the genuine nonflat ZMod 2 module. -/
lemma tensorCoefficient_not_flat : ¬ Module.Flat ℤ (ZMod 2) := coefficient_not_flat

end FilteredCompositionCokernelInteger
