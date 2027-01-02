/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.UnitScale
public import MathlibExt.Algebra.Homology.ShortComplex.UnitTopKernel
public import MathlibExt.Algebra.Homology.ShortComplex.ExactFactor
public import Mathlib.Algebra.Ring.NegOnePow

/-! Signed short exact sequences from a binary biproduct. -/

-- The examples and their fixtures are local to this test module.
set_option linter.privateModule false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.SignedExactnessTest

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private def splitRow (A B : C) : ShortComplex C :=
  ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) (by simp)

private theorem splitRow_exact (A B : C) : (splitRow A B).Exact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct A B).exact

example (A B : C) :
    (unitScale (splitRow A B) (-1 : ℤˣ)).Exact ∧
      (unitScale (splitRow A B) (-1 : ℤˣ)).f = -(biprod.inl : A ⟶ A ⊞ B) ∧
      (unitScale (splitRow A B) (-1 : ℤˣ)).g = -(biprod.snd : A ⊞ B ⟶ B) := by
  refine ⟨unitScale_exact _ _ (splitRow_exact A B), ?_, ?_⟩
  · change (-1 : ℤ) • (biprod.inl : A ⟶ A ⊞ B) = _
    exact neg_one_smul ℤ _
  · change (-1 : ℤ) • (biprod.snd : A ⊞ B ⟶ B) = _
    exact neg_one_smul ℤ _

example (A B : C) :
    (biprod.inl : A ⟶ A ⊞ B) ≫ (unitSmulSelfIso (-1 : ℤˣ) (A ⊞ B)).inv ≫
      (biprod.snd : A ⊞ B ⟶ B) = 0 := by
  let e := unitSmulSelfIso (-1 : ℤˣ) (A ⊞ B)
  let p : A ⊞ B ⟶ B := biprod.snd
  have he : e.hom ≫ p ≫ 𝟙 B = (-1 : ℤˣ) • (p ≫ (Iso.refl B).hom) := by
    change ((-1 : ℤˣ) • (𝟙 (A ⊞ B))) ≫ p ≫ 𝟙 B = (-1 : ℤˣ) • (p ≫ 𝟙 B)
    rw [CategoryTheory.Linear.units_smul_comp, Category.id_comp]
  exact zero_after_unit_conjugate e (Iso.refl B) (-1 : ℤˣ)
    (biprod.inl : A ⟶ A ⊞ B) p (𝟙 B) p he (by simp only [p, biprod.inl_snd])

example (A B D : C) (t : A ⟶ D) (ht : ((-1 : ℤˣ) • 𝟙 A) ≫ t = 0) : t = 0 := by
  let S := unitScale (splitRow A B) (-1 : ℤˣ)
  let i : A ⟶ S.X₂ := biprod.inl
  let f : S.X₁ ⟶ A := (-1 : ℤˣ) • 𝟙 A
  have hS : S.Exact := unitScale_exact _ _ (splitRow_exact A B)
  have hMono : Mono i := inferInstanceAs (Mono (biprod.inl : A ⟶ A ⊞ B))
  have hi : i ≫ S.g = 0 := by
    change (biprod.inl : A ⟶ A ⊞ B) ≫ ((-1 : ℤˣ) • (biprod.snd : A ⊞ B ⟶ B)) = 0
    simp only [CategoryTheory.Linear.comp_units_smul, biprod.inl_snd, smul_zero]
  have hf : f ≫ i = S.f := by
    change ((-1 : ℤˣ) • 𝟙 A) ≫ (biprod.inl : A ⟶ A ⊞ B) =
      (-1 : ℤˣ) • (biprod.inl : A ⟶ A ⊞ B)
    simp only [CategoryTheory.Linear.units_smul_comp, Category.id_comp]
  exact @Exact.factor_comp_eq_zero C _ _ S hS A D i hMono hi f hf t ht

end CategoryTheory.ShortComplex.SignedExactnessTest
