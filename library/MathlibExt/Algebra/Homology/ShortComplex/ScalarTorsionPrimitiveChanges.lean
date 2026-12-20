/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionBocksteinNaturality

/-!
# Changing original scalar Bockstein primitives

Changing a middle lift by an original first-row image changes its first primitive
by the corresponding scalar multiple. The first mod-scalar class is unchanged.
More generally, any two original lifts of the same torsion morphism give the same
class, by the native Bockstein characteristic equation. A section of the original
last map makes the Bockstein zero; a nonzero value therefore detects nonsplitting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : ShortComplex C) (hR : R.ShortExact) (n : ℤ)

/-- Adding a first-row image to the middle lift preserves its original final value. -/
theorem primitive_middle_change {A : C} (x₂ : A ⟶ R.X₂) (z : A ⟶ R.X₁) :
    (x₂ + z ≫ R.f) ≫ R.g = x₂ ≫ R.g := by
  rw [Preadditive.add_comp, Category.assoc, R.zero, Limits.comp_zero, add_zero]

/-- The corresponding first primitive changes by exactly n·z. -/
theorem primitive_first_change {A : C} (x₂ : A ⟶ R.X₂) (x₁ z : A ⟶ R.X₁)
    (h₁ : x₁ ≫ R.f = x₂ ≫ n • 𝟙 R.X₂) :
    (x₁ + n • z) ≫ R.f = (x₂ + z ≫ R.f) ≫ n • 𝟙 R.X₂ := by
  rw [Preadditive.add_comp, Preadditive.add_comp, h₁]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id]

/-- The scalar change of first primitive has zero class in the scalar cokernel. -/
theorem primitive_first_change_mod_scalar {A : C} (x₁ z : A ⟶ R.X₁) :
    (x₁ + n • z) ≫ cokernel.π (n • 𝟙 R.X₁) = x₁ ≫ cokernel.π (n • 𝟙 R.X₁) := by
  have hz : (n • z) ≫ cokernel.π (n • 𝟙 R.X₁) = 0 := by
    have hn : n • z = z ≫ n • 𝟙 R.X₁ := by
      simp only [Preadditive.comp_zsmul, Category.comp_id]
    rw [hn, Category.assoc, cokernel.condition, Limits.comp_zero]
  rw [Preadditive.add_comp, hz, add_zero]

/-- Any two original primitives of the same torsion morphism give the same mod-scalar class. -/
theorem primitive_class_independent {A : C} (x₃ : A ⟶ kernel (n • 𝟙 R.X₃))
    (x₂ y₂ : A ⟶ R.X₂) (x₁ y₁ : A ⟶ R.X₁)
    (hx₂ : x₂ ≫ R.g = x₃ ≫ kernel.ι (n • 𝟙 R.X₃))
    (hy₂ : y₂ ≫ R.g = x₃ ≫ kernel.ι (n • 𝟙 R.X₃))
    (hx₁ : x₁ ≫ R.f = x₂ ≫ n • 𝟙 R.X₂)
    (hy₁ : y₁ ≫ R.f = y₂ ≫ n • 𝟙 R.X₂) :
    x₁ ≫ cokernel.π (n • 𝟙 R.X₁) = y₁ ≫ cokernel.π (n • 𝟙 R.X₁) :=
  (bockstein_primitive R hR n x₃ x₂ x₁ hx₂ hx₁).symm.trans
    (bockstein_primitive R hR n x₃ y₂ y₁ hy₂ hy₁)

/-- A section of the original last map gives a zero scalar Bockstein. -/
theorem bockstein_zero_of_section (s : R.X₃ ⟶ R.X₂) (hs : s ≫ R.g = 𝟙 _) :
    bockstein R hR n = 0 := by
  have hx₂ : (kernel.ι (n • 𝟙 R.X₃) ≫ s) ≫ n • 𝟙 R.X₂ = 0 := by
    rw [Category.assoc, ← component_scalar_square n s, ← Category.assoc,
      kernel.condition, Limits.zero_comp]
  have h := bockstein_primitive R hR n (𝟙 (kernel (n • 𝟙 R.X₃)))
    (kernel.ι (n • 𝟙 R.X₃) ≫ s) 0
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
    (by rw [Limits.zero_comp, hx₂])
  simpa only [Category.id_comp, Limits.zero_comp] using h

/-- A nonzero scalar Bockstein value detects the absence of any original last-map section. -/
theorem no_section_of_bockstein_value_ne_zero {A : C}
    (x : A ⟶ kernel (n • 𝟙 R.X₃)) (hx : x ≫ bockstein R hR n ≠ 0) :
    ¬ ∃ s : R.X₃ ⟶ R.X₂, s ≫ R.g = 𝟙 _ := by
  rintro ⟨s, hs⟩
  apply hx
  rw [bockstein_zero_of_section R hR n s hs, Limits.comp_zero]

end CategoryTheory.ShortComplex.ScalarTorsion
