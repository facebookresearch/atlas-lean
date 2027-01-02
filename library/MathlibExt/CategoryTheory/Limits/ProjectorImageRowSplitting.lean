/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.IdempotentImageSplitting

/-!
# Splitting the image of a previous projector and one retained row

An explicit projector sum and row section/projection give the three
primitive splitting equations on the actual chosen images. The maps are
written in terms of native image inclusions and factorThruImage.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Limits

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

lemma projectorImageRow_split {X S : C} (P Q : X ⟶ X)
    (ρ : X ⟶ S) (s : S ⟶ X)
    (hP : P ≫ P = P) (hQ : Q ≫ Q = Q)
    (hdecomp : P = Q + ρ ≫ s) (hQρ : Q ≫ ρ = 0)
    (hsρ : s ≫ ρ = 𝟙 S) (hsPprojector : s ≫ P = s) :
    ((image.ι Q ≫ factorThruImage P) ≫ (image.ι P ≫ ρ) = 0) ∧
      ((s ≫ factorThruImage P) ≫ (image.ι P ≫ ρ) = 𝟙 S) ∧
      ((image.ι P ≫ factorThruImage Q) ≫ (image.ι Q ≫ factorThruImage P) +
        (image.ι P ≫ ρ) ≫ (s ≫ factorThruImage P) = 𝟙 (image P)) := by
  let sP := image.ι P
  let rP := factorThruImage P
  let sQ := image.ι Q
  let rQ := factorThruImage Q
  have hrPsP : rP ≫ sP = P := image.fac P
  have hsPrP : sP ≫ rP = 𝟙 (image P) := image_inclusion_projection P hP
  have hrQsQ : rQ ≫ sQ = Q := image.fac Q
  have hsQrQ : sQ ≫ rQ = 𝟙 (image Q) := image_inclusion_projection Q hQ
  have hPρ : P ≫ ρ = ρ := by
    rw [hdecomp, Preadditive.add_comp, hQρ, Category.assoc, hsρ,
      Category.comp_id, zero_add]
  have hsQρ : sQ ≫ ρ = 0 := by
    calc
      sQ ≫ ρ = (sQ ≫ rQ) ≫ (sQ ≫ ρ) := by rw [hsQrQ, Category.id_comp]
      _ = sQ ≫ (rQ ≫ sQ) ≫ ρ := by simp only [Category.assoc]
      _ = sQ ≫ Q ≫ ρ := by rw [hrQsQ]
      _ = 0 := by rw [hQρ, Limits.comp_zero]
  have hsP : sP ≫ P = sP := by
    calc
      sP ≫ P = sP ≫ (rP ≫ sP) := by rw [hrPsP]
      _ = (sP ≫ rP) ≫ sP := (Category.assoc _ _ _).symm
      _ = sP := by rw [hsPrP, Category.id_comp]
  have hfg : (sQ ≫ rP) ≫ (sP ≫ ρ) = 0 := by
    calc
      (sQ ≫ rP) ≫ (sP ≫ ρ) = sQ ≫ (rP ≫ sP) ≫ ρ := by simp only [Category.assoc]
      _ = sQ ≫ P ≫ ρ := by rw [hrPsP]
      _ = sQ ≫ ρ := by rw [hPρ]
      _ = 0 := hsQρ
  have hsg : (s ≫ rP) ≫ (sP ≫ ρ) = 𝟙 S := by
    calc
      (s ≫ rP) ≫ (sP ≫ ρ) = (s ≫ (rP ≫ sP)) ≫ ρ := by simp only [Category.assoc]
      _ = (s ≫ P) ≫ ρ := by rw [hrPsP]
      _ = 𝟙 S := by rw [hsPprojector, hsρ]
  have hds : (sP ≫ rQ) ≫ (sQ ≫ rP) + (sP ≫ ρ) ≫ (s ≫ rP) = 𝟙 (image P) := by
    calc
      (sP ≫ rQ) ≫ (sQ ≫ rP) + (sP ≫ ρ) ≫ (s ≫ rP) =
        (sP ≫ (rQ ≫ sQ)) ≫ rP + (sP ≫ (ρ ≫ s)) ≫ rP := by
          simp only [Category.assoc]
      _ = (sP ≫ Q) ≫ rP + (sP ≫ (ρ ≫ s)) ≫ rP := by rw [hrQsQ]
      _ = (sP ≫ (Q + ρ ≫ s)) ≫ rP := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = (sP ≫ P) ≫ rP := by rw [← hdecomp]
      _ = 𝟙 (image P) := by rw [hsP, hsPrP]
  exact ⟨hfg, hsg, hds⟩

end CategoryTheory.Limits
