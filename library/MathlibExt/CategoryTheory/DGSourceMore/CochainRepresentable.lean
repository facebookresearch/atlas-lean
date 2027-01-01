/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Representability of cochains and mapping cones

Let `C` be a preadditive category with binary biproducts, `x` a cochain complex in `C` and `n` an
integer. The functor sending a cochain complex `y` to the group of cochains of degree `n` from `y`
to `x` is representable, by the mapping cone of the identity of `x⟦n⟧`
(`MathlibExt.DGSource.exists_universal_cochain`). The file also contains two properties of the
inclusion of a cochain complex into the mapping cone of its identity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

universe v u

namespace MathlibExt.DGSource
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/- For every cochain complex `x` and every integer `n`, there is a cochain `ω` of degree `n` with
target `x` such that every cochain of degree `n` with target `x` is the composite of `ω` with a
unique morphism. -/
theorem exists_universal_cochain (x : CochainComplex C ℤ) (n : ℤ) :
    ∃ (r : CochainComplex C ℤ) (ω : Cochain r x n), ∀ (y : CochainComplex C ℤ) (c : Cochain y x n),
      ∃! f : y ⟶ r, (Cochain.ofHom f).comp ω (zero_add n) = c := by
  let z := x⟦n⟧
  let φ : z ⟶ z := 𝟙 z
  refine ⟨mappingCone φ, (mappingCone.snd φ).rightUnshift n (zero_add n), fun y c => ?_⟩
  let β : Cochain y z 0 := c.rightShift n 0 (zero_add n)
  let α : Cocycle y z 1 := Cocycle.mk (-δ 0 1 β) 2 rfl (by rw [δ_neg, δ_δ, neg_zero])
  have key (f : y ⟶ mappingCone φ) :
      (Cochain.ofHom f).comp ((mappingCone.snd φ).rightUnshift n (zero_add n)) (zero_add n) =
        ((Cochain.ofHom f).comp (mappingCone.snd φ) (zero_add 0)).rightUnshift n (zero_add n) :=
    (Cochain.rightUnshift_comp _ _ _ _ _ _ _).symm
  have hsnd (f : y ⟶ mappingCone φ) :
      δ 0 1 ((Cochain.ofHom f).comp (mappingCone.snd φ) (zero_add 0)) =
        -(Cochain.ofHom f).comp (mappingCone.fst φ).1 (zero_add 1) := by
    rw [δ_zero_cochain_comp, δ_ofHom, Cochain.zero_comp, smul_zero, add_zero, mappingCone.δ_snd,
      Cochain.comp_id, Cochain.comp_neg]
    exact zero_add 1
  refine ⟨mappingCone.lift φ α β (by simp [α, φ]), ?_, fun f hf => ?_⟩
  · dsimp only
    rw [key, mappingCone.lift_snd, Cochain.rightUnshift_rightShift]
  · dsimp only at hf
    have h : (Cochain.ofHom f).comp (mappingCone.snd φ) (zero_add 0) = β := by
      change _ = c.rightShift n 0 (zero_add n)
      rw [← hf, key, Cochain.rightShift_rightUnshift]
    apply Cochain.ofHom_injective
    rw [mappingCone.ext_cochain_to_iff φ 0 1 rfl]
    refine ⟨?_, ?_⟩
    · rw [mappingCone.lift_fst, ← neg_inj, ← hsnd, h]
      simp [α]
    · rw [mappingCone.lift_snd, h]

lemma exists_inr_comp (P x : CochainComplex C ℤ) (n : ℤ) (c : Cochain P x n) :
    ∃ c' : Cochain (mappingCone (𝟙 P)) x n,
      (Cochain.ofHom (mappingCone.inr (𝟙 P))).comp c' (zero_add n) = c := by
  refine ⟨(mappingCone.snd (𝟙 P)).comp c (zero_add n), ?_⟩
  rw [mappingCone.inr_snd_assoc]

/- A homotopy to zero for the restriction to `P` of a morphism on the mapping cone of `𝟙 P`. -/
noncomputable def homotopyOfInr {P Q : CochainComplex C ℤ} (h : mappingCone (𝟙 P) ⟶ Q) :
    Homotopy (mappingCone.inr (𝟙 P) ≫ h) 0 :=
  (Cochain.equivHomotopy _ _).symm
    ⟨(mappingCone.inl (𝟙 P)).comp (Cochain.ofHom h) (add_zero (-1)), by
      rw [Cochain.ofHom_zero, add_zero, δ_comp_zero_cochain _ _ 0 (neg_add_cancel 1), δ_ofHom,
        Cochain.comp_zero, zero_add, mappingCone.δ_inl, ← Cochain.ofHom_comp, Category.id_comp]⟩

end MathlibExt.DGSource
