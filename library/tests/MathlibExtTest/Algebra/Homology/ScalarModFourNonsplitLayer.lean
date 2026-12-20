/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductExactLayers
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonsplit finite scalar layer with nonzero middle coefficient action

The order-two subgroup of ZMod4 and reduction to ZMod2 form a short exact
integer-module row. It has no integer-linear section. Multiplication by two
kills both endpoints but acts nontrivially on the middle unit. The concrete
coefficient row map retains these three actual values simultaneously.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.ScalarModFourNonsplitLayer

abbrev M₂ : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)
abbrev M₄ : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 4)

def inclusionAdd : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by simp
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

def inclusion : M₂ ⟶ M₄ := ModuleCat.ofHom inclusionAdd.toIntLinearMap

def projectionAdd : ZMod 4 →+ ZMod 2 where
  toFun x := if x = 0 ∨ x = 2 then 0 else 1
  map_zero' := by simp
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

def projection : M₄ ⟶ M₂ := ModuleCat.ofHom projectionAdd.toIntLinearMap

lemma inclusion_projection_zero : inclusion ≫ projection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> decide

def layerRow : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk inclusion projection inclusion_projection_zero

instance inclusion_mono : Mono inclusion :=
  (ModuleCat.mono_iff_injective inclusion).2 (by decide)

instance projection_epi : Epi projection :=
  (ModuleCat.epi_iff_surjective projection).2 (by decide)

lemma layerRow_exact : layerRow.Exact :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact layerRow).2 (by decide)

lemma layerRow_shortExact : layerRow.ShortExact where
  exact := layerRow_exact
  mono_f := inferInstanceAs (Mono inclusion)
  epi_g := inferInstanceAs (Epi projection)

/-- The actual finite layer has no integer-linear section. -/
theorem layerRow_no_section : ¬ ∃ s : M₂ ⟶ M₄, s ≫ projection = 𝟙 M₂ := by
  rintro ⟨s, hs⟩
  have hv : projection (s (1 : ZMod 2)) = (1 : ZMod 2) :=
    congrArg (fun a : M₂ ⟶ M₂ => a (1 : ZMod 2)) hs
  have ht : (2 : ℤ) • s (1 : ZMod 2) = 0 := by
    rw [← map_zsmul]
    have h : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [h, map_zero]
  generalize hval : s (1 : ZMod 2) = x at hv ht
  fin_cases x <;> norm_num [projection, projectionAdd] at hv ht

abbrev doubleMiddle : M₄ ⟶ M₄ := (2 : ℤ) • 𝟙 M₄

lemma doubleMiddle_inclusion : inclusion ≫ doubleMiddle = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> norm_num [inclusion, inclusionAdd, doubleMiddle]

lemma doubleMiddle_projection : doubleMiddle ≫ projection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> norm_num [projection, projectionAdd, doubleMiddle]

/-- The original scalar acts by zero at both endpoints and doubling in the middle. -/
def doubleLayerCoefficient : layerRow ⟶ layerRow where
  τ₁ := 0
  τ₂ := doubleMiddle
  τ₃ := 0
  comm₁₂ := (Limits.zero_comp _).trans doubleMiddle_inclusion.symm
  comm₂₃ := doubleMiddle_projection.trans ((Limits.comp_zero _).symm)

lemma doubleMiddle_unit : doubleMiddle (1 : ZMod 4) = (2 : ZMod 4) := by
  norm_num [doubleMiddle]

lemma doubleMiddle_nonzero : doubleMiddle ≠ 0 := by
  intro h
  have hu := doubleMiddle_unit
  rw [h] at hu
  norm_num at hu

/-- The actual coefficient map has zero endpoints and a nonzero middle component. -/
theorem coefficient_zero_endpoints_nonzero_middle :
    doubleLayerCoefficient.τ₁ = 0 ∧ doubleLayerCoefficient.τ₃ = 0 ∧
      doubleLayerCoefficient.τ₂ (1 : ZMod 4) = 2 ∧ doubleLayerCoefficient.τ₂ ≠ 0 :=
  ⟨rfl, rfl, doubleMiddle_unit, doubleMiddle_nonzero⟩

/-- The same positive scalar-product quotient layer exists on the original integers. -/
theorem integer_scalar_product_layer_shortExact :
    (scalarProductCokernelRow (ModuleCat.of ℤ ℤ) 2 2).ShortExact := by
  letI : Mono ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) := by
    apply (ModuleCat.mono_iff_injective _).2
    intro x y h
    have hp : (2 : ℤ) * x = 2 * y := by
      simpa [ModuleCat.hom_zsmul, ModuleCat.hom_id, zsmul_eq_mul] using h
    omega
  exact scalarProductCokernelRow_shortExact (ModuleCat.of ℤ ℤ) 2 2

end MathlibExtTest.ScalarModFourNonsplitLayer
