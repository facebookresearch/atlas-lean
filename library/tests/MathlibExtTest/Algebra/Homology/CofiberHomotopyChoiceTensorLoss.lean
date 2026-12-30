/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.CofiberHomotopyChoiceInteger
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Tensor coefficients identify different integral cofiber choices

Tensoring on the left by ZMod 2 kills integer multiplication by two.
The coefficient object on the integers is nevertheless nonzero, and
multiplication by one survives. The original choice-two shear has a
nonidentity degree-one homology action, but its mapped chain map is the
identity. Likewise, two different native descents with identity target
restriction become the same mapped descent.

The original multiplication-by-two map is monic, while its coefficient
image is the zero map on a proved nonzero tensor module. This detects
nonflatness independently of the cofiber comparison, which remains the
actual native additive comparison throughout.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CofiberHomotopyChoiceTensorLoss

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex.homotopyCofiber
open CofiberHomotopyChoiceInteger CategoryTheory.MonoidalCategory
open scoped TensorProduct

/-- The actual tensor-left functor by the integer module ZMod 2.
Source: derived here. -/
def H : C ⥤ C := tensorLeft (ModuleCat.of ℤ (ZMod 2))

/-- Tensor-left has its native additive functor instance.
Source: derived here. -/
instance H_additive : H.Additive := by
  dsimp [H]
  infer_instance

local notation "FH" => H.mapHomologicalComplex (ComplexShape.down ℤ)

/-- The coefficient module has exponent two, by induction on its native tensor.
Source: derived here. -/
theorem tensor_add_self (x : H.obj Z) : x + x = 0 := by
  revert x
  change ∀ x : ZMod 2 ⊗[ℤ] ℤ, x + x = 0
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have h : a + a = 0 := by rw [← two_mul, htwo, zero_mul]
    rw [← TensorProduct.add_tmul, h, TensorProduct.zero_tmul]
  | add x y hx hy =>
    rw [add_add_add_comm x y x y, hx, hy, zero_add]

/-- Integer multiplication by two is the sum of two identity maps.
Source: derived here. -/
theorem integerScale_two : integerScale 2 = 𝟙 Z + 𝟙 Z := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) * x = x + x
  ring

/-- The mapped multiplication-by-two map is actually zero.
Source: derived here. -/
theorem map_integerScale_two : H.map (integerScale 2) = 0 := by
  rw [integerScale_two, H.map_add, H.map_id]
  ext x
  exact tensor_add_self x

/-- The mapped adjacent homotopy component is zero.
Source: derived here. -/
theorem map_entry_two : H.map (entry 2) = 0 := by
  rw [entry, H.map_comp, H.map_comp, map_integerScale_two, zero_comp, comp_zero]

/-- Every component of the integer choice-two loop is killed by the functor.
Source: derived here. -/
theorem map_integerLoop_two (i j : ℤ) : H.map ((integerLoop 2).hom i j) = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 1
    · subst i
      subst j
      rw [integerLoop_entry, map_entry_two]
    · have h : (integerLoop 2).hom i j = 0 := by simp [integerLoop, hi, hj]
      rw [h, H.map_zero]
  · have h : (integerLoop 2).hom i j = 0 := by simp [integerLoop, hi]
    rw [h, H.map_zero]

/-- The coefficient image of the nonidentity choice-two shear is the identity.
Source: derived here. -/
theorem map_shear_two_eq_id : (FH).map (shear 2) = 𝟙 ((FH).obj cone) := by
  have e : (FH).map (shear 2) = (FH).map (shear 0) := by
    apply (map_homotopyChangeMap_eq_iff H (integerLoop 2) (integerLoop 0) cover).2
    intro i j
    rw [map_integerLoop_two]
    simp only [integerLoop_zero, Homotopy.refl_hom, H.map_zero]
  calc
    _ = (FH).map (shear 0) := e
    _ = (FH).map (𝟙 cone : cone ⟶ cone) :=
      congrArg (fun f : cone ⟶ cone => (FH).map f) shear_zero
    _ = 𝟙 ((FH).obj cone) := (FH).map_id cone

/-- The changed loop descent also has zero coefficient image.
Source: derived here. -/
theorem map_loopDescent_two_zero : (FH).map (loopDescent (φ := arrow) (integerLoop 2)) = 0 := by
  exact (map_loopDescent_eq_zero_iff H (integerLoop 2)).2 map_integerLoop_two

/-- Two different descents with the same identity restriction become equal
after tensor coefficients. Source: derived here. -/
theorem map_choiceDescent_two : (FH).map (choiceDescent 2) = (FH).map baseline := by
  rw [choiceDescent_translate, (FH).map_add, map_loopDescent_two_zero, add_zero]

/-- A specific pure tensor proves the coefficient module is nonzero.
Source: derived here. -/
def tensorUnit : H.obj Z := (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)

/-- The native right unitor reads the tensor unit as one in ZMod 2.
Source: derived here. -/
theorem tensorUnit_ne_zero : tensorUnit ≠ 0 := by
  intro h
  change (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) = 0 at h
  have q := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  rw [TensorProduct.rid_tmul, one_smul, LinearEquiv.map_zero] at q
  exact (by decide : (2 : ℕ) ≠ 1) (ZMod.one_eq_zero_iff.mp q)

/-- Multiplication by one survives as the coefficient identity map.
Source: derived here. -/
theorem map_integerScale_one_ne_zero : H.map (integerScale 1) ≠ 0 := by
  have h : integerScale 1 = 𝟙 Z := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (1 : ℤ) * x = x
    exact one_mul _
  rw [h, H.map_id]
  intro e
  have q := congrArg (fun f : H.obj Z ⟶ H.obj Z => f tensorUnit) e
  change tensorUnit = 0 at q
  exact tensorUnit_ne_zero q

/-- The choice-one shear survives, so the functor does not kill every loop.
Source: derived here. -/
theorem map_shear_one_ne_id : (FH).map (shear 1) ≠ 𝟙 ((FH).obj cone) := by
  intro e
  have q : (FH).map (shear 1) = (FH).map (shear 0) := by
    calc
      _ = 𝟙 ((FH).obj cone) := e
      _ = (FH).map (𝟙 cone : cone ⟶ cone) := ((FH).map_id cone).symm
      _ = (FH).map (shear 0) :=
        congrArg (fun f : cone ⟶ cone => (FH).map f) shear_zero.symm
  have h := (map_homotopyChangeMap_eq_iff H (integerLoop 1) (integerLoop 0) cover).1 q
  have z := h 0 1
  rw [integerLoop_entry, integerLoop_entry, entry_zero, H.map_zero] at z
  have r : H.map (integerScale 1) = 0 := by
    calc
      _ = H.map sourceSelf.inv ≫ H.map (entry 1) ≫ H.map targetSelf.hom := by
        rw [← H.map_comp, ← H.map_comp, entry_read]
      _ = 0 := by rw [z, zero_comp, comp_zero]
  exact map_integerScale_one_ne_zero r

/-- Integer doubling is originally monic.
Source: derived here. -/
theorem integerScale_two_mono : Mono (integerScale 2) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

/-- Its mapped zero endomorphism is not monic on the nonzero coefficient module.
Source: derived here. -/
theorem map_integerScale_two_not_mono : ¬ Mono (H.map (integerScale 2)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).1 h
  have q : (H.map (integerScale 2)) tensorUnit = (H.map (integerScale 2)) 0 := by
    rw [map_integerScale_two]
    rfl
  exact tensorUnit_ne_zero (hi q)

/-- The original nonidentity homology action and the mapped identity coexist
with genuine monicity loss under the same tensor functor.
Source: derived here. -/
theorem integral_choice_and_nonflat_loss :
    homologyMap (shear 2) 1 ≠ 𝟙 (cone.homology 1) ∧
      (FH).map (shear 2) = 𝟙 ((FH).obj cone) ∧
      choiceDescent 2 ≠ baseline ∧ (FH).map (choiceDescent 2) = (FH).map baseline ∧
      Mono (integerScale 2) ∧ ¬ Mono (H.map (integerScale 2)) :=
  ⟨shear_two_homology_ne_id, map_shear_two_eq_id, choiceDescent_ne_baseline 2 (by norm_num),
    map_choiceDescent_two, integerScale_two_mono, map_integerScale_two_not_mono⟩

end CofiberHomotopyChoiceTensorLoss
