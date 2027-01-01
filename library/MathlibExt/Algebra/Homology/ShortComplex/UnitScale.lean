/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Linear.Basic

/-! Exactness is preserved by actual invertible integer scaling of the row differentials. -/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

noncomputable def unitSmulSelfIso (u : ℤˣ) (X : C) : X ≅ X where
  hom := u • 𝟙 X
  inv := u⁻¹ • 𝟙 X
  hom_inv_id := by
    simp [smul_smul]
  inv_hom_id := by
    simp [smul_smul]

noncomputable def unitScale (S : ShortComplex C) (u : ℤˣ) : ShortComplex C :=
  ShortComplex.mk (u • S.f) (u • S.g) (by
    simp only [CategoryTheory.Linear.units_smul_comp,
      CategoryTheory.Linear.comp_units_smul, S.zero, smul_zero])

/-- The three actual scalar Isos intertwine the original and scaled row maps. -/
noncomputable def unitScaleIso (S : ShortComplex C) (u : ℤˣ) : S ≅ unitScale S u :=
  ShortComplex.isoMk (Iso.refl S.X₁)
    (unitSmulSelfIso u S.X₂) (unitSmulSelfIso (u * u) S.X₃)
    (by
      change (𝟙 S.X₁) ≫ (u • S.f) = S.f ≫ (u • 𝟙 S.X₂)
      rw [Category.id_comp, CategoryTheory.Linear.comp_units_smul, Category.comp_id])
    (by
      simp only [unitScale, unitSmulSelfIso,
        CategoryTheory.Linear.units_smul_comp, CategoryTheory.Linear.comp_units_smul,
        Category.id_comp, Category.comp_id, smul_smul])

lemma unitScale_exact (S : ShortComplex C) (u : ℤˣ) (hS : S.Exact) :
    (unitScale S u).Exact :=
  ShortComplex.exact_of_iso (unitScaleIso S u) hS

lemma epi_unit_smul {X Y : C} (u : ℤˣ) (f : X ⟶ Y) [Epi f] : Epi (u • f) := by
  have h : u • f = (unitSmulSelfIso u X).hom ≫ f := by
    simp only [unitSmulSelfIso, CategoryTheory.Linear.units_smul_comp, Category.id_comp]
  rw [h]
  infer_instance

end CategoryTheory.ShortComplex
