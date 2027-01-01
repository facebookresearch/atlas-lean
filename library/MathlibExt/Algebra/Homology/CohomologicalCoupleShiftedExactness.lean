/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleStage

/-!
# Equality transports for shifted exact-couple rows

The downward map uses the explicit group-index transport. An exact row at
x-s therefore transports to the actual downward row at x, without replacing
that map by an untyped index convention.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

lemma transportIndexedMorphism {C : Type*} [Category* C] {α : Type*}
    {A B : α → C} (f : ∀ i, A i ⟶ B i) {i j : α} (h : i = j) :
    eqToHom (congrArg A h) ≫ f j = f i ≫ eqToHom (congrArg B h) := by
  subst j
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

lemma down_zero_of_shift_zero {C : Type*} [Category* C] [Abelian C]
    {κ : Type*} [AddCommGroup κ] (s : κ) (E D : κ → C)
    (k : ∀ x, E x ⟶ D x) (iUp : ∀ x, D (x + s) ⟶ D x)
    (hz : ∀ x, k (x + s) ≫ iUp x = 0) (x : κ) :
    k x ≫ downMap s D iUp x = 0 := by
  let y := x - s
  have hy : y + s = x := sub_add_cancel x s
  calc
    k x ≫ downMap s D iUp x =
        eqToHom (congrArg E hy.symm) ≫ (k (y + s) ≫ iUp y) := by
      change k x ≫ (eqToHom (congrArg D hy.symm) ≫ iUp y) =
        eqToHom (congrArg E hy.symm) ≫ (k (y + s) ≫ iUp y)
      rw [← Category.assoc, ← transportIndexedMorphism k hy.symm, Category.assoc]
    _ = 0 := by rw [hz y, Limits.comp_zero]

lemma down_exact_of_shift_exact {C : Type*} [Category* C] [Abelian C]
    {κ : Type*} [AddCommGroup κ] (s : κ) (E D : κ → C)
    (k : ∀ x, E x ⟶ D x) (iUp : ∀ x, D (x + s) ⟶ D x)
    (hz : ∀ x, k (x + s) ≫ iUp x = 0)
    (he : ∀ x, (ShortComplex.mk (k (x + s)) (iUp x) (hz x)).Exact)
    (x : κ) :
    (ShortComplex.mk (k x) (downMap s D iUp x)
      (down_zero_of_shift_zero s E D k iUp hz x)).Exact := by
  let y := x - s
  have hy : y + s = x := sub_add_cancel x s
  let T : ShortComplex C := ShortComplex.mk (k (y + s)) (iUp y) (hz y)
  let U : ShortComplex C := ShortComplex.mk (k x) (downMap s D iUp x)
    (down_zero_of_shift_zero s E D k iUp hz x)
  let φ : T ⟶ U := ShortComplex.homMk
    (eqToHom (congrArg E hy)) (eqToHom (congrArg D hy)) (𝟙 (D y))
    (by
      change eqToHom (congrArg E hy) ≫ k x =
        k (y + s) ≫ eqToHom (congrArg D hy)
      exact transportIndexedMorphism k hy)
    (by
      change eqToHom (congrArg D hy) ≫
          (eqToHom (congrArg D hy.symm) ≫ iUp y) = iUp y ≫ 𝟙 (D y)
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id])
  letI : Epi φ.τ₁ := by
    change Epi (eqToHom (congrArg E hy))
    infer_instance
  letI : IsIso φ.τ₂ := by
    change IsIso (eqToHom (congrArg D hy))
    infer_instance
  letI : Mono φ.τ₃ := by
    change Mono (𝟙 (D y))
    infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (he y)

end CategoryTheory.CohomologicalCouple
