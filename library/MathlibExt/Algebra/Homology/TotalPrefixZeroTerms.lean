/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductPrefixTails

/-!
# Zero retained terms and the actual full product tail

If every retained cell has zero identity, native totalDesc makes the
prefix projector zero. Its actual image complex then has zero identity.
After native unop, the actual prefix projection is zero. The zero-kernel
isomorphism identifies its kernel with the supplied full product total.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

section

variable {C : Type*} [Category* C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [TotalComplexShape (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)]
  [K.HasTotal (ComplexShape.down ℤ)]

lemma totalPrefixProjector_zero_of_kept_id_zero (N : ℤ)
    (hz : ∀ i j : ℤ, j ≤ N → 𝟙 ((K.X i).X j) = 0) (n : ℤ) :
    K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ N) n = 0 := by
  classical
  apply HomologicalComplex₂.total.hom_ext
  intro i j hi
  dsimp only [totalTermProjector]
  rw [HomologicalComplex₂.ι_totalDesc, Limits.comp_zero]
  by_cases hj : j ≤ N
  · have hι : K.ιTotal (ComplexShape.down ℤ) i j n hi = 0 := by
      calc
        K.ιTotal (ComplexShape.down ℤ) i j n hi =
            𝟙 ((K.X i).X j) ≫ K.ιTotal (ComplexShape.down ℤ) i j n hi := by
              rw [Category.id_comp]
        _ = 0 := by rw [hz i j hj, Limits.zero_comp]
    simpa only [hj, ↓reduceIte, ↓reduceDIte] using hι
  · simp only [hj, ↓reduceIte, ↓reduceDIte]

lemma totalPrefixComplex_id_zero_of_kept_id_zero (N : ℤ)
    (hz : ∀ i j : ℤ, j ≤ N → 𝟙 ((K.X i).X j) = 0) :
    𝟙 (K.totalPrefixComplex (ComplexShape.down ℤ) N) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  let X := (K.total (ComplexShape.down ℤ)).X n
  let P : X ⟶ X := K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ N) n
  let s : image P ⟶ X := image.ι P
  let r : X ⟶ image P := factorThruImage P
  have hp : P = 0 := K.totalPrefixProjector_zero_of_kept_id_zero N hz n
  have hsr : s ≫ r = 𝟙 (image P) := image_inclusion_projection P
    (K.totalTermProjector_idempotent (ComplexShape.down ℤ) (fun j => j ≤ N) n)
  have hrs : r ≫ s = P := image.fac P
  have hP : s ≫ P = 0 :=
    Eq.trans (congrArg (fun f : X ⟶ X => s ≫ f) hp) Limits.comp_zero
  have hs : s = 0 :=
    Eq.trans (Category.id_comp s).symm
      (Eq.trans (congrArg (fun f : image P ⟶ image P => f ≫ s) hsr.symm)
        (Eq.trans (Category.assoc s r s)
          (Eq.trans (congrArg (fun f : X ⟶ X => s ≫ f) hrs) hP)))
  change 𝟙 (image P) = 0
  exact Eq.trans hsr.symm
    (Eq.trans (congrArg (fun f : image P ⟶ X => f ≫ r) hs) Limits.zero_comp)

end

section

variable {D : Type*} [Category* D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [TotalComplexShape (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)]
  [K.HasTotal (ComplexShape.down ℤ)]

lemma productPrefixComplex_id_zero_of_kept_id_zero (N : ℤ)
    (hz : ∀ i j : ℤ, j ≤ N → 𝟙 ((K.X i).X j) = 0) :
    𝟙 (K.productPrefixComplex (ComplexShape.down ℤ) N) = 0 := by
  have h := K.totalPrefixComplex_id_zero_of_kept_id_zero N hz
  apply HomologicalComplex.hom_ext
  intro n
  let P := K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ N) n
  have hn := congrArg (fun f => f.f n) h
  change 𝟙 (image P) = 0 at hn
  change (𝟙 (image P)).unop = (0 : image P ⟶ image P).unop
  exact congrArg (fun f : image P ⟶ image P => f.unop) hn

lemma productPrefixProjection_zero_of_kept_id_zero (N : ℤ)
    (hz : ∀ i j : ℤ, j ≤ N → 𝟙 ((K.X i).X j) = 0) :
    K.productPrefixProjection (ComplexShape.down ℤ) N = 0 := by
  calc
    K.productPrefixProjection (ComplexShape.down ℤ) N =
        K.productPrefixProjection (ComplexShape.down ℤ) N ≫
          𝟙 (K.productPrefixComplex (ComplexShape.down ℤ) N) := by
            rw [Category.comp_id]
    _ = 0 := by rw [K.productPrefixComplex_id_zero_of_kept_id_zero N hz, Limits.comp_zero]

/-- A zero prefix projection identifies its kernel with the full product total. -/
noncomputable def productPrefixTailFullIsoOfKeptIdZero (N : ℤ)
    (hz : ∀ i j : ℤ, j ≤ N → 𝟙 ((K.X i).X j) = 0) :
    K.productPrefixTail (ComplexShape.down ℤ) N ≅
      K.productTotalComplex (ComplexShape.down ℤ) := by
  let A := K.productTotalComplex (ComplexShape.down ℤ)
  let B := K.productPrefixComplex (ComplexShape.down ℤ) N
  let f : A ⟶ B := K.productPrefixProjection (ComplexShape.down ℤ) N
  have hf : f = 0 := K.productPrefixProjection_zero_of_kept_id_zero N hz
  change kernel f ≅ A
  exact kernelIsoOfEq hf ≪≫ (kernelZeroIsoSource : kernel (0 : A ⟶ B) ≅ A)

end

end HomologicalComplex₂
