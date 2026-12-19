/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonCoefficients
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonzero filtered-range cokernel lost under coefficient reduction

Doubling on the integers is not strict from the zero filtration to the whole
target. Its native range-comparison cokernel has the nonzero class of two.
Reduction modulo two gives a commuting coefficient square to the zero map
on ZMod 2, which is strict for the corresponding filtrations. The induced
native cokernel map is zero, despite the nonzero source class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap

namespace FilteredRangeComparisonModTwo

/-- The original integer doubling map. -/
def doubling : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- The source filtration of doubling is zero. -/
abbrev sourceFiltration : Submodule ℤ ℤ := ⊥

/-- The target filtration is the whole integer module. -/
abbrev targetFiltration : Submodule ℤ ℤ := ⊤

/-- The original filtrations are compatible with doubling. -/
lemma compatible : sourceFiltration ≤ targetFiltration.comap doubling := bot_le

/-- The actual filtered-range comparison as a module morphism. -/
abbrev comparison := ModuleCat.ofHom
  (doubling.filteredRangeComparison sourceFiltration targetFiltration compatible)

/-- The native chosen cokernel of the original comparison. -/
abbrev rangeCokernel : ModuleCat ℤ := cokernel comparison

/-- A nonzero vector in the actual doubling range. -/
def rangeTwo : doubling.range ⊓ targetFiltration :=
  ⟨2, ⟨⟨1, rfl⟩, trivial⟩⟩

/-- The original comparison is zero because its source filtration vanishes. -/
lemma comparison_eq_zero : comparison = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : (x : ℤ) = 0 := x.property
  change (2 : ℤ) * (x : ℤ) = 0
  rw [hx, mul_zero]

/-- The native zero-map cokernel chart is the original doubling range. -/
def rangeCokernelIso : rangeCokernel ≅ ModuleCat.of ℤ (doubling.range ⊓ targetFiltration) :=
  cokernelIsoOfEq comparison_eq_zero ≪≫ cokernelZeroIsoTarget

/-- The zero-map chart retains the actual cokernel projection. -/
@[reassoc]
lemma rangeCokernelIso_π : cokernel.π comparison ≫ rangeCokernelIso.hom = 𝟙 _ := by
  simp only [rangeCokernelIso, Iso.trans_hom, ← Category.assoc,
    π_comp_cokernelIsoOfEq_hom, cokernelZeroIsoTarget_hom, cokernel.π_desc]

/-- The native cokernel point represented by the doubling-range vector two. -/
def nonzeroRangeClass : rangeCokernel := cokernel.π comparison rangeTwo

/-- The chosen range class has original integer coordinate two. -/
lemma nonzeroRangeClass_coordinate : (rangeCokernelIso.hom nonzeroRangeClass : ℤ) = 2 := by
  have h := congrArg
    (fun f : ModuleCat.of ℤ (doubling.range ⊓ targetFiltration) ⟶
      ModuleCat.of ℤ (doubling.range ⊓ targetFiltration) => f rangeTwo)
    rangeCokernelIso_π
  change rangeCokernelIso.hom nonzeroRangeClass = rangeTwo at h
  exact congrArg Subtype.val h

/-- The range class is genuinely nonzero in the native cokernel. -/
lemma nonzeroRangeClass_ne_zero : nonzeroRangeClass ≠ 0 := by
  intro h
  have hx := nonzeroRangeClass_coordinate
  rw [h, map_zero] at hx
  norm_num at hx

/-- Integer doubling is not strict at these original filtrations. -/
lemma doubling_not_strict : ¬doubling.IsStrictAt sourceFiltration targetFiltration := by
  intro h
  have hz := (doubling.filteredRangeCokernel_isZero_iff
    sourceFiltration targetFiltration compatible).mpr h
  have hp : cokernel.π comparison = 0 := hz.eq_of_tgt _ _
  have hx := congrArg (fun f => f rangeTwo) hp
  exact nonzeroRangeClass_ne_zero hx

/-- The actual coefficient quotient to ZMod 2. -/
def reduction : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The target coefficient map is the zero endomorphism. -/
def targetMap : ZMod 2 →ₗ[ℤ] ZMod 2 := 0

/-- The reduced source filtration remains zero. -/
abbrev reducedSource : Submodule ℤ (ZMod 2) := ⊥

/-- The reduced target filtration remains the whole module. -/
abbrev reducedTarget : Submodule ℤ (ZMod 2) := ⊤

/-- The coefficient quotient commutes with the original doubling map. -/
def reductionSquare : StrictnessSquare doubling sourceFiltration targetFiltration
    targetMap reducedSource reducedTarget where
  source := reduction
  target := reduction
  comm := by
    apply LinearMap.ext
    intro z
    change (0 : ZMod 2) = (((2 : ℤ) * z : ℤ) : ZMod 2)
    simp
  map_source := bot_le
  map_target := by intro x hx; trivial

/-- The reduced map is filtration-compatible. -/
lemma reduced_compatible : reducedSource ≤ reducedTarget.comap targetMap := bot_le

/-- The actual reduced zero map is strict. -/
lemma reduced_strict : targetMap.IsStrictAt reducedSource reducedTarget := by
  change (⊥ : Submodule ℤ (ZMod 2)).map (0 : ZMod 2 →ₗ[ℤ] ZMod 2) =
    (0 : ZMod 2 →ₗ[ℤ] ZMod 2).range ⊓ ⊤
  simp

/-- The reduced native range-comparison cokernel vanishes. -/
lemma reduced_rangeCokernel_isZero :
    IsZero (targetMap.filteredRangeCokernel reducedSource reducedTarget reduced_compatible) :=
  (targetMap.filteredRangeCokernel_isZero_iff reducedSource reducedTarget
    reduced_compatible).mpr reduced_strict

/-- The actual coefficient quotient kills the entire source range-comparison cokernel. -/
lemma reductionRangeCokernelMap_eq_zero :
    reductionSquare.filteredRangeCokernelMap compatible reduced_compatible = 0 :=
  reduced_rangeCokernel_isZero.eq_of_tgt _ _

/-- The coefficient quotient kills the specific nonzero range class. -/
lemma reductionRangeCokernelMap_nonzero_class :
    reductionSquare.filteredRangeCokernelMap compatible reduced_compatible
      nonzeroRangeClass = 0 := by
  rw [reductionRangeCokernelMap_eq_zero]
  rfl

end FilteredRangeComparisonModTwo
