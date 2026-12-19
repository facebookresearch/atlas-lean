/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Reindexed product differences and actual source squares

For an arbitrary index type, a reindexing r and morphisms X(r(a)) → X(a)
give an actual endomorphism of the chosen product. Its difference from
identity has the original projection-minus-bond formula. A family map
intertwining the bonds intertwines these difference operators. Only the
particular products are required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {α : Type w}

/-- The actual reindexed product difference is identity minus the native
product map whose a-projection uses the r(a)-projection and the bond b(a).
No kernel, exactness, or invertibility property is part of this definition. -/
def reindexedDifference (X : α → C) [HasProduct X]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) : ∏ᶜ X ⟶ ∏ᶜ X :=
  𝟙 (∏ᶜ X) - Pi.map' r b

/-- Every original projection reads the actual difference as its own
projection minus the reindexed projection followed by the original bond. -/
@[reassoc]
lemma reindexedDifference_π (X : α → C) [HasProduct X]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) (a : α) :
    reindexedDifference X r b ≫ Pi.π X a =
      Pi.π X a - Pi.π X (r a) ≫ b a := by
  simp only [reindexedDifference, Preadditive.sub_comp,
    Category.id_comp, Pi.map'_comp_π]

/-- Identity reindexing with identity bonds gives the actual zero operator.
This also records that the product difference need not be invertible. -/
lemma reindexedDifference_id (X : α → C) [HasProduct X] :
    reindexedDifference X id (fun a => 𝟙 (X a)) = 0 := by
  rw [reindexedDifference, Pi.map'_id_id, sub_self]

/-- A pointwise original square of bonds gives the actual square of product
differences. The family map is arbitrary and need not be invertible. -/
lemma reindexedDifference_map (X Y : α → C) [HasProduct X] [HasProduct Y]
    (r : α → α) (bX : ∀ a, X (r a) ⟶ X a) (bY : ∀ a, Y (r a) ⟶ Y a)
    (a : ∀ i, X i ⟶ Y i)
    (ha : ∀ i, bX i ≫ a i = a (r i) ≫ bY i) :
    reindexedDifference X r bX ≫ Pi.map a =
      Pi.map a ≫ reindexedDifference Y r bY := by
  have hshift : Pi.map' r bX ≫ Pi.map a = Pi.map a ≫ Pi.map' r bY := by
    rw [Pi.map'_comp_map, Pi.map_comp_map']
    apply congrArg (fun q : ∀ i, X (r i) ⟶ Y i => Pi.map' r q)
    funext i
    exact ha i
  simp only [reindexedDifference, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, hshift]

/-- Two successive original bond squares retain their order in the product
difference rectangle. This uses the actual two family maps and their squares. -/
lemma reindexedDifference_map_comp (X Y Z : α → C)
    [HasProduct X] [HasProduct Y] [HasProduct Z]
    (r : α → α) (bX : ∀ i, X (r i) ⟶ X i)
    (bY : ∀ i, Y (r i) ⟶ Y i) (bZ : ∀ i, Z (r i) ⟶ Z i)
    (a : ∀ i, X i ⟶ Y i) (a' : ∀ i, Y i ⟶ Z i)
    (ha : ∀ i, bX i ≫ a i = a (r i) ≫ bY i)
    (ha' : ∀ i, bY i ≫ a' i = a' (r i) ≫ bZ i) :
    reindexedDifference X r bX ≫ (Pi.map a ≫ Pi.map a') =
      (Pi.map a ≫ Pi.map a') ≫ reindexedDifference Z r bZ := by
  calc
    reindexedDifference X r bX ≫ (Pi.map a ≫ Pi.map a') =
        (reindexedDifference X r bX ≫ Pi.map a) ≫ Pi.map a' :=
      (Category.assoc _ _ _).symm
    _ = (Pi.map a ≫ reindexedDifference Y r bY) ≫ Pi.map a' := by
      rw [reindexedDifference_map X Y r bX bY a ha]
    _ = Pi.map a ≫ (reindexedDifference Y r bY ≫ Pi.map a') :=
      Category.assoc _ _ _
    _ = Pi.map a ≫ (Pi.map a' ≫ reindexedDifference Z r bZ) := by
      rw [reindexedDifference_map Y Z r bY bZ a' ha']
    _ = (Pi.map a ≫ Pi.map a') ≫ reindexedDifference Z r bZ :=
      (Category.assoc _ _ _).symm

end CategoryTheory.Limits.Pi
