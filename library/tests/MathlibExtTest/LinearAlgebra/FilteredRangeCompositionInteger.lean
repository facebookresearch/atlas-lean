/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeCompositionResidual
public import MathlibExtTest.LinearAlgebra.FilteredCompositionIntegerDiagonal
public import Mathlib.Tactic

/-!
# Nonzero integer composition classes in native range coordinates

The published integer diagonal example has two individually strict filtered
maps whose composite is the identity from the zero filtration to the whole
target. Its existing preimage-obstruction class of one gives a nonzero native
range-cokernel point. The composition map has zero source; its native cokernel
still has a class with integer readout one. Doubling remains injective on the
original range cokernel but loses its nonzero pure tensor after tensoring with
ZMod 2. All original maps and filtrations are reused.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap
open scoped TensorProduct
open FilteredCompositionIntegerDiagonal

namespace FilteredRangeCompositionInteger

/-- The actual native filtered-range cokernel of the original identity composite. -/
abbrev rangeCokernel := (second.comp first).filteredRangeCokernel
  sourceFiltration targetFiltration
  (first.filteredCompositionSource_le second sourceFiltration diagonal
    targetFiltration first_compatible second_compatible)

/-- The constructed original-preimage chart of the actual composite range cokernel. -/
abbrev originalChart : ModuleCat.of ℤ obstruction ≅ rangeCokernel :=
  (second.comp first).filteredRangeObstructionIso sourceFiltration targetFiltration
    (first.filteredCompositionSource_le second sourceFiltration diagonal
      targetFiltration first_compatible second_compatible)

/-- The original integer class of one in the native range-comparison cokernel. -/
def rangeWitness : rangeCokernel := originalChart.hom witness

/-- The original integer readout, composed with the constructed inverse chart. -/
def rangeReadout : rangeCokernel →ₗ[ℤ] ℤ := readout.comp originalChart.inv.hom

/-- The original-preimage and native range charts retain the class of one. -/
lemma originalChart_roundtrip : originalChart.inv rangeWitness = witness := by
  exact congrArg (fun f : ModuleCat.of ℤ obstruction ⟶ ModuleCat.of ℤ obstruction =>
    f witness) originalChart.hom_inv_id

/-- The chosen native range point has the original integer coordinate one. -/
lemma rangeReadout_witness : rangeReadout rangeWitness = 1 := by
  change readout (originalChart.inv rangeWitness) = 1
  rw [originalChart_roundtrip, readout_witness]

/-- The chosen native range point is genuinely nonzero. -/
lemma rangeWitness_ne_zero : rangeWitness ≠ 0 := by
  intro h
  have he := rangeReadout_witness
  rw [h, map_zero] at he
  norm_num at he

/-- The original native composition map in filtered-range coordinates. -/
abbrev compositionMap := first.compositionFilteredRangeCokernelMap second
  sourceFiltration diagonal targetFiltration first_compatible second_compatible

/-- Strictness of the first original factor makes the composition-map source a zero object. -/
lemma first_rangeCokernel_isZero :
    IsZero (first.filteredRangeCokernel sourceFiltration diagonal first_compatible) :=
  (first.filteredRangeCokernel_isZero_iff sourceFiltration diagonal first_compatible).
    mpr first_strict

/-- The actual composition map is zero, with its nonzero target retained. -/
lemma compositionMap_eq_zero : compositionMap = 0 :=
  first_rangeCokernel_isZero.eq_of_src _ _

/-- The native zero-map cokernel chart is the original composite range cokernel. -/
def compositionZeroChart : cokernel compositionMap ≅ rangeCokernel :=
  cokernelIsoOfEq compositionMap_eq_zero ≪≫ cokernelZeroIsoTarget

/-- The zero-map chart retains the native composition projection. -/
@[reassoc]
lemma compositionZeroChart_π : cokernel.π compositionMap ≫ compositionZeroChart.hom = 𝟙 _ := by
  simp only [compositionZeroChart, Iso.trans_hom, ← Category.assoc,
    π_comp_cokernelIsoOfEq_hom, cokernelZeroIsoTarget_hom, cokernel.π_desc]

/-- The original class of one in the native cokernel of the composition comparison. -/
def compositionWitness : cokernel compositionMap := cokernel.π compositionMap rangeWitness

/-- The native composition class retains integer readout one. -/
lemma compositionWitness_readout :
    rangeReadout (compositionZeroChart.hom compositionWitness) = 1 := by
  have he := congrArg (fun f : rangeCokernel ⟶ rangeCokernel => f rangeWitness)
    compositionZeroChart_π
  change compositionZeroChart.hom compositionWitness = rangeWitness at he
  rw [he, rangeReadout_witness]

/-- The native composition-cokernel class is genuinely nonzero. -/
lemma compositionWitness_ne_zero : compositionWitness ≠ 0 := by
  intro h
  have he := compositionWitness_readout
  rw [h, map_zero, map_zero] at he
  norm_num at he

/-- The range-coordinate composition criterion detects the existing nonstrict composite. -/
lemma composition_rangeCokernel_not_isZero : ¬IsZero (cokernel compositionMap) := by
  intro hz
  exact composite_not_strict
    ((first.isStrictAt_comp_iff_isZero_filteredRangeCompositionCokernel second
      sourceFiltration diagonal targetFiltration first_compatible second_compatible
      first_strict).mpr hz)

/-- The integer readout is injective on the native range cokernel. -/
lemma rangeReadout_injective : Function.Injective rangeReadout :=
  readout_injective.comp
    ((ModuleCat.mono_iff_injective originalChart.inv).mp inferInstance)

/-- Doubling on the original native range cokernel. -/
def rangeDouble : rangeCokernel →ₗ[ℤ] rangeCokernel := (2 : ℤ) • LinearMap.id

/-- Doubling is injective before any coefficient tensoring. -/
lemma rangeDouble_injective : Function.Injective rangeDouble := by
  intro a b hab
  apply rangeReadout_injective
  have he := congrArg rangeReadout hab
  simp only [rangeDouble, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, smul_eq_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) he

/-- The original doubled range class has integer coordinate two. -/
lemma rangeDouble_witness_readout : rangeReadout (rangeDouble rangeWitness) = 2 := by
  change rangeReadout ((2 : ℤ) • rangeWitness) = 2
  rw [map_smul, rangeReadout_witness]
  norm_num

/-- The original doubled range class remains nonzero. -/
lemma rangeDouble_witness_ne_zero : rangeDouble rangeWitness ≠ 0 := by
  intro h
  have he := rangeDouble_witness_readout
  rw [h, map_zero] at he
  norm_num at he

/-- A nonzero pure tensor of the actual original native range class. -/
def rangeTensorWitness : rangeCokernel ⊗[ℤ] ZMod 2 := rangeWitness ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The original integer readout after right tensoring with ZMod 2. -/
def rangeTensorReadout : rangeCokernel ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.lid ℤ (ZMod 2)).toLinearMap.comp
    (TensorProduct.map rangeReadout LinearMap.id)

/-- The pure tensor retains the nonzero coefficient coordinate one. -/
lemma rangeTensorReadout_witness : rangeTensorReadout rangeTensorWitness = 1 := by
  simp [rangeTensorReadout, rangeTensorWitness, rangeReadout_witness]

/-- The actual native range-class pure tensor is nonzero. -/
lemma rangeTensorWitness_ne_zero : rangeTensorWitness ≠ 0 := by
  intro h
  have he := rangeTensorReadout_witness
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- The actual right tensor of the original injective doubling map. -/
def rangeTensorDouble : rangeCokernel ⊗[ℤ] ZMod 2 →ₗ[ℤ] rangeCokernel ⊗[ℤ] ZMod 2 :=
  rangeDouble.rTensor (ZMod 2)

/-- Tensoring kills the original doubled class by the genuine tensor balancing relation. -/
lemma rangeTensorDouble_witness : rangeTensorDouble rangeTensorWitness = 0 := by
  simp only [rangeTensorDouble, rangeTensorWitness, LinearMap.rTensor_tmul,
    rangeDouble, LinearMap.smul_apply, LinearMap.id_apply,
    ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]
  have h : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [h, TensorProduct.tmul_zero]

/-- The actual right tensor loses injectivity on the proved nonzero class. -/
lemma rangeTensorDouble_not_injective : ¬Function.Injective rangeTensorDouble := by
  intro hi
  apply rangeTensorWitness_ne_zero
  apply hi
  rw [rangeTensorDouble_witness, map_zero]

end FilteredRangeCompositionInteger
