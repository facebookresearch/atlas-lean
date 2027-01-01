/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberQuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Coordinates of the cone map of a strict square -/

public section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace CochainComplex.mappingCone

variable {k : Type*} [Ring k] {A B A' B' : CochainComplex (ModuleCat k) ℤ}
    (f : A ⟶ B) (g : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B') (h : f ≫ v = u ≫ g)

/-- The map of cones sends the first summand according to `u`. -/
@[reassoc] theorem inl_map_f (i : ℤ) :
    (inl f).v (i + 1) i (by omega) ≫ (map f g u v h).f i =
      u.f (i + 1) ≫ (inl g).v (i + 1) i (by omega) := by
  simp only [map, inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

/-- The map of cones sends the second summand according to `v`. -/
@[reassoc] theorem inr_map_f (i : ℤ) :
    (inr f).f i ≫ (map f g u v h).f i = v.f i ≫ (inr g).f i := by
  simp only [map, inr_f_desc_f, HomologicalComplex.comp_f]

/-- The first coordinate of the induced map of cones is determined by `u`. -/
@[reassoc] theorem map_f_fst (i : ℤ) :
    (map f g u v h).f i ≫ (fst g).1.v i (i + 1) rfl =
      (fst f).1.v i (i + 1) rfl ≫ u.f (i + 1) := by
  apply ext_from f (i + 1) i rfl
  · simp [inl_map_f_assoc]
  · simp [inr_map_f_assoc]

/-- The second coordinate of the induced map of cones is determined by `v`. -/
@[reassoc] theorem map_f_snd (i : ℤ) :
    (map f g u v h).f i ≫ (snd g).v i i (add_zero i) =
      (snd f).v i i (add_zero i) ≫ v.f i := by
  apply ext_from f (i + 1) i rfl
  · simp [inl_map_f_assoc]
  · simp [inr_map_f_assoc]

/-- A commutative square with degreewise surjective vertical maps is degreewise surjective
on cones. -/
theorem map_f_surjective (hu : ∀ i, Function.Surjective (u.f i))
    (hv : ∀ i, Function.Surjective (v.f i)) (i : ℤ) :
    Function.Surjective ((map f g u v h).f i) := by
  intro y
  obtain ⟨a, ha⟩ := hu (i + 1) ((fst g).1.v i (i + 1) rfl y)
  obtain ⟨b, hb⟩ := hv i ((snd g).v i i (add_zero _) y)
  refine ⟨(inl f).v (i + 1) i (by omega) a + (inr f).f i b, ?_⟩
  rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, inl_map_f, inr_map_f,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ha, hb]
  have e := CategoryTheory.congr_fun (id_X g i (i + 1) rfl) y
  exact e

end CochainComplex.mappingCone
