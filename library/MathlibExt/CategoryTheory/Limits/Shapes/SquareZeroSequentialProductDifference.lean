/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SplitSequentialProductDifference

/-!
# A sequential product difference with square-zero adjacent bonds

For an actual product of a sequence X, adjacent bond composites equal to zero
make its shift square zero. The original first-minus-shift operator then has
the explicit inverse first-plus-shift. Bond sections and exactness of products
are not hypotheses. The projection equations retain every original bond.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits

open CategoryTheory CategoryTheory.Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Let X : ℕ → C have its actual chosen product P, and let
bₙ : Xₙ₊₁ ⟶ Xₙ satisfy bₙ₊₁ ≫ bₙ = 0. The native reindexed product
map T has projection T ≫ πₙ = πₙ₊₁ ≫ bₙ. Its square is zero because
each projection of T² contains the displayed adjacent composite. -/
theorem sequentialProductShift_square_zero (X : ℕ → C) [HasProduct X]
    (b : ∀ n, X (n + 1) ⟶ X n)
    (hb : ∀ n, b (n + 1) ≫ b n = 0) :
    Pi.map' Nat.succ b ≫ Pi.map' Nat.succ b = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.map'_comp_π, Pi.map'_comp_π_assoc,
    hb n, comp_zero, zero_comp]

/-- For the same actual product P and adjacent-zero bonds b, the difference
δ = id_P − T followed by id_P + T is id_P. This is the finite expansion
(id − T)(id + T) = id − T² using the proven original shift square. -/
theorem sequentialProductDifference_comp_plus (X : ℕ → C) [HasProduct X]
    (b : ∀ n, X (n + 1) ⟶ X n)
    (hb : ∀ n, b (n + 1) ≫ b n = 0) :
    (𝟙 (∏ᶜ X) - Pi.map' Nat.succ b) ≫
      (𝟙 (∏ᶜ X) + Pi.map' Nat.succ b) = 𝟙 (∏ᶜ X) := by
  simp only [sub_comp, comp_add, Category.id_comp, Category.comp_id,
    sequentialProductShift_square_zero X b hb, sub_zero]
  abel

/-- For the same X,P,b, the candidate inverse id_P + T followed by the
original difference id_P − T is also id_P. Both orders use the actual
adjacent-zero bond composites, so no invertibility premise is supplied. -/
theorem sequentialProductPlus_comp_difference (X : ℕ → C) [HasProduct X]
    (b : ∀ n, X (n + 1) ⟶ X n)
    (hb : ∀ n, b (n + 1) ≫ b n = 0) :
    (𝟙 (∏ᶜ X) + Pi.map' Nat.succ b) ≫
      (𝟙 (∏ᶜ X) - Pi.map' Nat.succ b) = 𝟙 (∏ᶜ X) := by
  simp only [add_comp, comp_sub, Category.id_comp, Category.comp_id,
    sequentialProductShift_square_zero X b hb, sub_zero]
  abel

/-- For an actual sequential product P with bₙ₊₁ ≫ bₙ = 0, this is the
earned isomorphism with hom id_P − T and inv id_P + T. It packages the
two proved finite expansion identities and uses the original chosen P. -/
def squareZeroSequentialProductDifferenceIso (X : ℕ → C) [HasProduct X]
    (b : ∀ n, X (n + 1) ⟶ X n)
    (hb : ∀ n, b (n + 1) ≫ b n = 0) : ∏ᶜ X ≅ ∏ᶜ X where
  hom := 𝟙 (∏ᶜ X) - Pi.map' Nat.succ b
  inv := 𝟙 (∏ᶜ X) + Pi.map' Nat.succ b
  hom_inv_id := sequentialProductDifference_comp_plus X b hb
  inv_hom_id := sequentialProductPlus_comp_difference X b hb

/-- For the displayed X,P,b,hb and n : ℕ, the hom of the earned
isomorphism reads πₙ − πₙ₊₁ ≫ bₙ. This is exactly the original
sequential product-difference characteristic used by the split-bond API. -/
@[reassoc]
theorem squareZeroSequentialProductDifferenceIso_hom_π (X : ℕ → C)
    [HasProduct X] (b : ∀ n, X (n + 1) ⟶ X n)
    (hb : ∀ n, b (n + 1) ≫ b n = 0) (n : ℕ) :
    (squareZeroSequentialProductDifferenceIso X b hb).hom ≫ Pi.π X n =
      Pi.π X n - Pi.π X (n + 1) ≫ b n := by
  simp only [squareZeroSequentialProductDifferenceIso, sub_comp,
    Category.id_comp, Pi.map'_comp_π]

/-- For the same X,P,b,hb and n, the inverse reads
πₙ + πₙ₊₁ ≫ bₙ. The plus sign is determined by the two inverse
identities, and the original transition is retained in every coordinate. -/
@[reassoc]
theorem squareZeroSequentialProductDifferenceIso_inv_π (X : ℕ → C)
    [HasProduct X] (b : ∀ n, X (n + 1) ⟶ X n)
    (hb : ∀ n, b (n + 1) ≫ b n = 0) (n : ℕ) :
    (squareZeroSequentialProductDifferenceIso X b hb).inv ≫ Pi.π X n =
      Pi.π X n + Pi.π X (n + 1) ≫ b n := by
  simp only [squareZeroSequentialProductDifferenceIso, add_comp,
    Category.id_comp, Pi.map'_comp_π]

/-- Let δ be an original endomorphism of the chosen product P satisfying
the first-minus-bond projection equations used by the split-bond API.
If adjacent original bonds compose to zero, δ is isomorphic without
requiring any bond section: product extensionality identifies δ with
the hom of the earned square-zero difference isomorphism. -/
theorem squareZeroSequentialProductDifference_isIso_of_projection
    (X : ℕ → C) [HasProduct X] (b : ∀ n, X (n + 1) ⟶ X n)
    (hb : ∀ n, b (n + 1) ≫ b n = 0) (δ : ∏ᶜ X ⟶ ∏ᶜ X)
    (hδ : ∀ n, δ ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) ≫ b n) :
    IsIso δ := by
  have h : δ = (squareZeroSequentialProductDifferenceIso X b hb).hom := by
    apply Pi.hom_ext
    intro n
    rw [hδ, squareZeroSequentialProductDifferenceIso_hom_π]
  rw [h]
  infer_instance

end CategoryTheory.Limits
