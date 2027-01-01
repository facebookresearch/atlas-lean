/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.UnitScale

/-! A zero image of a connecting map stays zero under actual unit conjugation. -/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma zero_after_unit_conjugate
    {A B B' D D' E : C} (θ : B ≅ B') (η : D ≅ D') (u : ℤˣ)
    (a : A ⟶ B') (δ : B' ⟶ E) (t : E ⟶ D') (g : B ⟶ D)
    (ht : θ.hom ≫ δ ≫ t = u • (g ≫ η.hom)) (ha : a ≫ δ = 0) :
    a ≫ θ.inv ≫ g = 0 := by
  let χ : D ⟶ D' := (unitSmulSelfIso u D).hom ≫ η.hom
  haveI : IsIso χ := by dsimp only [χ]; infer_instance
  apply (cancel_mono χ).1
  calc
    (a ≫ θ.inv ≫ g) ≫ χ =
        u • ((a ≫ θ.inv) ≫ (g ≫ η.hom)) := by
          simp only [χ, unitSmulSelfIso, Category.assoc,
            CategoryTheory.Linear.comp_units_smul,
            CategoryTheory.Linear.units_smul_comp, Category.id_comp, Category.comp_id]
    _ = (a ≫ θ.inv) ≫ (u • (g ≫ η.hom)) := by
          rw [CategoryTheory.Linear.comp_units_smul]
    _ = (a ≫ θ.inv) ≫ (θ.hom ≫ δ ≫ t) := by rw [ht]
    _ = (a ≫ δ) ≫ t := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = 0 ≫ χ := by simp only [ha, Limits.zero_comp]

end CategoryTheory.ShortComplex
