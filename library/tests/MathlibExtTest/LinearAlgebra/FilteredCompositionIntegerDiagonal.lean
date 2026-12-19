/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionFamilies
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCoefficients
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic

/-!
# Strict factors with nonstrict composite over the integers

The first-coordinate inclusion f : ℤ → ℤ² is strict from 0 to the diagonal.
First projection g : ℤ² → ℤ is strict from the diagonal to ℤ. Their composite
is the identity, which is not strict from 0 to ℤ. Its obstruction is ℤ and
its composition residual is nonzero. Tensoring the injective doubling map
of this obstruction with ℤ/2 kills a nonzero pure tensor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace FilteredCompositionIntegerDiagonal

open LinearMap TensorProduct
open scoped TensorProduct

/-- Inclusion into the first coordinate. -/
def first : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.id.prod 0

/-- Projection onto the first coordinate. -/
def second : (ℤ × ℤ) →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ

/-- The diagonal is the middle filtration submodule. -/
def diagonal : Submodule ℤ (ℤ × ℤ) :=
  (LinearMap.id.prod LinearMap.id : ℤ →ₗ[ℤ] ℤ × ℤ).range

/-- The source filtration is zero. -/
abbrev sourceFiltration : Submodule ℤ ℤ := ⊥

/-- The final filtration is the whole integer module. -/
abbrev targetFiltration : Submodule ℤ ℤ := ⊤

/-- The source filtration is preserved by inclusion. -/
theorem first_compatible : sourceFiltration ≤ diagonal.comap first := bot_le

/-- The middle filtration is preserved by projection. -/
theorem second_compatible : diagonal ≤ targetFiltration.comap second := by
  intro x hx
  simp [targetFiltration]

/-- Projection after inclusion is the identity. -/
theorem second_comp_first : second.comp first = LinearMap.id := by ext x; rfl

/-- The first-coordinate image meets the diagonal only in zero. -/
theorem range_first_inf_diagonal : first.range ⊓ diagonal = ⊥ := by
  apply Submodule.eq_bot_iff.mpr
  intro x hx
  obtain ⟨a, rfl⟩ := hx.1
  obtain ⟨b, hb⟩ := hx.2
  have hzero : b = 0 := congrArg Prod.snd hb
  have heq : b = a := congrArg Prod.fst hb
  subst b
  have ha : a = 0 := heq.symm
  subst a
  rfl

/-- Inclusion is strict at the zero and diagonal submodules. -/
theorem first_strict : first.IsStrictAt sourceFiltration diagonal := by
  change (⊥ : Submodule ℤ ℤ).map first = first.range ⊓ diagonal
  rw [Submodule.map_bot, range_first_inf_diagonal]

/-- Projection is surjective. -/
theorem second_surjective : Function.Surjective second := fun x => ⟨(x, 0), rfl⟩

/-- Projection maps the diagonal onto the whole integer module. -/
theorem diagonal_map_second : diagonal.map second = ⊤ := by
  apply Submodule.eq_top_iff.mpr
  intro x
  exact ⟨(x, x), ⟨x, rfl⟩, rfl⟩

/-- Projection is strict at the diagonal and whole module. -/
theorem second_strict : second.IsStrictAt diagonal targetFiltration := by
  change diagonal.map second = second.range ⊓ ⊤
  rw [diagonal_map_second, LinearMap.range_eq_top.mpr second_surjective, top_inf_eq]

/-- The composite is not strict from zero to the whole module. -/
theorem composite_not_strict :
    ¬(second.comp first).IsStrictAt sourceFiltration targetFiltration := by
  intro hs
  have he := congrArg (fun S : Submodule ℤ ℤ => (1 : ℤ) ∈ S) hs
  change ((1 : ℤ) ∈ (sourceFiltration.map (second.comp first))) =
    ((1 : ℤ) ∈ (second.comp first).range ⊓ targetFiltration) at he
  simp [sourceFiltration, targetFiltration, second_comp_first] at he

/-- The composite strictness obstruction is an integer quotient module. -/
abbrev obstruction :=
  (second.comp first).StrictnessObstruction sourceFiltration targetFiltration

/-- The composition residual of the two strict arrows is nontrivial. -/
theorem residual_not_subsingleton :
    ¬Subsingleton
      (first.CompositionResidual second sourceFiltration diagonal targetFiltration) := by
  intro hs
  exact composite_not_strict
    ((first.isStrictAt_comp_iff_residual second sourceFiltration diagonal targetFiltration
      first_compatible second_compatible first_strict).mpr hs)

/-- An obstruction class reads its integer representative. -/
def readout : obstruction →ₗ[ℤ] ℤ :=
  ((sourceFiltration ⊔ (second.comp first).ker).comap
    (targetFiltration.comap (second.comp first)).subtype).liftQ
      (targetFiltration.comap (second.comp first)).subtype (by
        intro x hx
        change (x : ℤ) ∈ sourceFiltration ⊔ (second.comp first).ker at hx
        change (x : ℤ) = 0
        simpa [sourceFiltration, second_comp_first] using hx)

/-- The readout sends every represented preimage to its integer value. -/
theorem readout_mk (x : targetFiltration.comap (second.comp first)) :
    readout (Submodule.Quotient.mk x) = (x : ℤ) := rfl

/-- The readout is injective. -/
theorem readout_injective : Function.Injective readout := by
  intro x y hxy
  obtain ⟨a, rfl⟩ :=
    ((sourceFiltration ⊔ (second.comp first).ker).comap
      (targetFiltration.comap (second.comp first)).subtype).mkQ_surjective x
  obtain ⟨b, rfl⟩ :=
    ((sourceFiltration ⊔ (second.comp first).ker).comap
      (targetFiltration.comap (second.comp first)).subtype).mkQ_surjective y
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext hxy

/-- Every integer has a represented obstruction class. -/
theorem readout_surjective : Function.Surjective readout := by
  intro x
  exact ⟨Submodule.Quotient.mk ⟨x, by simp [targetFiltration]⟩, rfl⟩

/-- The obstruction is canonically isomorphic to the integer module. -/
def obstructionEquiv : obstruction ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective readout ⟨readout_injective, readout_surjective⟩

/-- The class of one is an obstruction witness. -/
def witness : obstruction := Submodule.Quotient.mk ⟨1, by simp [targetFiltration]⟩

/-- The witness has integer readout one. -/
theorem readout_witness : readout witness = 1 := rfl

/-- The obstruction witness is nonzero. -/
theorem witness_ne_zero : witness ≠ 0 := by
  intro h
  have he := congrArg readout h
  rw [readout_witness, readout.map_zero] at he
  norm_num at he

/-- Doubling is an endomorphism of the composite obstruction. -/
def doubleMap : obstruction →ₗ[ℤ] obstruction := (2 : ℤ) • LinearMap.id

/-- Doubling is injective on the integer obstruction module. -/
theorem doubleMap_injective : Function.Injective doubleMap := by
  intro x y hxy
  apply readout_injective
  have he : (2 : ℤ) * readout x = (2 : ℤ) * readout y := by
    simpa only [doubleMap, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      smul_eq_mul] using congrArg readout hxy
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) he

/-- The doubled obstruction witness is nonzero before tensoring. -/
theorem double_witness_ne_zero : doubleMap witness ≠ 0 := by
  intro h
  have he := congrArg readout h
  simp [doubleMap, readout_witness] at he

/-- The tensor witness uses the coefficient class of one modulo two. -/
def tensorWitness : obstruction ⊗[ℤ] ZMod 2 := witness ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The quotient readout and tensor left unitor read the coefficient of a tensor. -/
def tensorReadout : obstruction ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.lid ℤ (ZMod 2)).toLinearMap.comp
    (TensorProduct.map readout LinearMap.id)

/-- The tensor witness still has readout one modulo two. -/
theorem tensorReadout_witness : tensorReadout tensorWitness = 1 := by
  simp [tensorReadout, tensorWitness, readout_witness]

/-- The pure tensor witness is nonzero. -/
theorem tensorWitness_ne_zero : tensorWitness ≠ 0 := by
  intro h
  have he := congrArg tensorReadout h
  rw [tensorReadout_witness, tensorReadout.map_zero] at he
  norm_num at he

/-- Tensoring the doubling map uses the same original linear endomorphism. -/
def tensorDouble : obstruction ⊗[ℤ] ZMod 2 →ₗ[ℤ] obstruction ⊗[ℤ] ZMod 2 :=
  doubleMap.rTensor (ZMod 2)

/-- Tensor balance kills the doubled witness modulo two. -/
theorem tensorDouble_witness : tensorDouble tensorWitness = 0 := by
  change (doubleMap witness) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  change ((2 : ℤ) • witness) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  have htwo : (2 : ℤ) • (1 : ZMod 2) = 0 := by norm_num
  rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_smul, htwo, TensorProduct.tmul_zero]

/-- The tensor image of an injective doubling map is not injective. -/
theorem tensorDouble_not_injective : ¬Function.Injective tensorDouble := by
  intro hi
  exact tensorWitness_ne_zero (hi (by rw [tensorDouble_witness, tensorDouble.map_zero]))

/-- The coefficient module modulo two is genuinely nonflat over the integers. -/
theorem coefficient_not_flat : ¬Module.Flat ℤ (ZMod 2) := by
  intro h
  letI := h
  exact tensorDouble_not_injective
    (Module.Flat.rTensor_preserves_injective_linearMap doubleMap doubleMap_injective)

/-- Both factors satisfy their strictness conditions while the composite does not. -/
theorem strict_factors_nonstrict_composite :
    first.IsStrictAt sourceFiltration diagonal ∧
      second.IsStrictAt diagonal targetFiltration ∧
        ¬(second.comp first).IsStrictAt sourceFiltration targetFiltration :=
  ⟨first_strict, second_strict, composite_not_strict⟩

end FilteredCompositionIntegerDiagonal
