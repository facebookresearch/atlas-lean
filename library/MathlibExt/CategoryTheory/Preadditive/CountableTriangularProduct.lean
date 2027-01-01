/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public meta import Mathlib.Tactic

/-!
# Lower-triangular isomorphisms of countable categorical products

An invertible diagonal and arbitrary finitely many earlier-row entries give
an isomorphism between the two supplied countable products. The inverse row
is constructed by well-founded recursion, with no global nilpotence condition.
Only preadditivity and these two products are required: no field, abelian
category or category-wide product/finite-product assumption is used.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (X Y : ℕ → C) [HasProduct X] [HasProduct Y]
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)

/-- The actual n-th row has its invertible diagonal and only earlier coordinates. -/
def lowerTriangularRow (n : ℕ) : ∏ᶜ X ⟶ Y n :=
  Pi.π X n ≫ (d n).hom + ∑ k : Fin n, Pi.π X k.val ≫ a n k

/-- Native product lift of the original lower-triangular row maps. -/
def lowerTriangularMap : ∏ᶜ X ⟶ ∏ᶜ Y :=
  Pi.lift (lowerTriangularRow X Y d a)

@[reassoc (attr := simp)]
theorem lowerTriangularMap_π (n : ℕ) :
    lowerTriangularMap X Y d a ≫ Pi.π Y n = lowerTriangularRow X Y d a n :=
  Pi.lift_comp_π _ _

/-- The inverse n-th row is a finite correction using strictly earlier inverse rows. -/
def lowerTriangularInverseRow (n : ℕ) : ∏ᶜ Y ⟶ X n :=
  WellFounded.fix Nat.lt_wfRel.wf
    (fun n rec => (Pi.π Y n - ∑ k : Fin n, rec k.val k.isLt ≫ a n k) ≫ (d n).inv) n

/-- The original well-founded recursion equation retains the actual diagonal inverse. -/
theorem lowerTriangularInverseRow_eq (n : ℕ) :
    lowerTriangularInverseRow X Y d a n =
      (Pi.π Y n - ∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k) ≫
        (d n).inv :=
  WellFounded.fix_eq Nat.lt_wfRel.wf _ n

/-- Native product lift of the recursively earned inverse rows. -/
def lowerTriangularInverseMap : ∏ᶜ Y ⟶ ∏ᶜ X :=
  Pi.lift (lowerTriangularInverseRow X Y d a)

@[reassoc (attr := simp)]
theorem lowerTriangularInverseMap_π (n : ℕ) :
    lowerTriangularInverseMap X Y d a ≫ Pi.π X n = lowerTriangularInverseRow X Y d a n :=
  Pi.lift_comp_π _ _

/-- The first inverse coordinate is the original first projection followed by d0 inverse. -/
theorem lowerTriangularInverseRow_zero :
    lowerTriangularInverseRow X Y d a 0 = Pi.π Y 0 ≫ (d 0).inv := by
  simpa using lowerTriangularInverseRow_eq X Y d a 0

/-- The original first forward coordinate has no off-diagonal correction. -/
theorem lowerTriangularMap_π_zero :
    lowerTriangularMap X Y d a ≫ Pi.π Y 0 = Pi.π X 0 ≫ (d 0).hom := by
  simpa [lowerTriangularRow] using lowerTriangularMap_π X Y d a 0

/-- Each recursively earned inverse row cancels the finite correction in the forward row. -/
theorem lowerTriangularInverseRow_cancel (n : ℕ) :
    lowerTriangularInverseRow X Y d a n ≫ (d n).hom +
        ∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k = Pi.π Y n := by
  calc
    _ = ((Pi.π Y n - ∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k) ≫
        (d n).inv) ≫ (d n).hom +
          ∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k :=
      congrArg (fun r => r ≫ (d n).hom +
        ∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k)
        (lowerTriangularInverseRow_eq X Y d a n)
    _ = Pi.π Y n := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact sub_add_cancel _ _

/-- The inverse lift carries each original forward row back to its target projection. -/
theorem lowerTriangularInverseMap_row (n : ℕ) :
    lowerTriangularInverseMap X Y d a ≫ lowerTriangularRow X Y d a n = Pi.π Y n := by
  calc
    _ = lowerTriangularInverseRow X Y d a n ≫ (d n).hom +
        ∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k := by
      simp only [lowerTriangularRow, Preadditive.comp_add, Preadditive.comp_sum,
        lowerTriangularInverseMap_π_assoc]
    _ = Pi.π Y n := lowerTriangularInverseRow_cancel X Y d a n

/-- Strong induction proves the other coordinate identity with only finite earlier-row sums. -/
theorem lowerTriangularMap_inverseRow (n : ℕ) :
    lowerTriangularMap X Y d a ≫ lowerTriangularInverseRow X Y d a n = Pi.π X n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  have hs : lowerTriangularMap X Y d a ≫
      (∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k) =
      ∑ k : Fin n, Pi.π X k.val ≫ a n k := by
    rw [Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Category.assoc, ih k.val k.isLt]
  calc
    _ = (lowerTriangularMap X Y d a ≫
        (Pi.π Y n - ∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k)) ≫
          (d n).inv := by
      rw [lowerTriangularInverseRow_eq, ← Category.assoc]
    _ = (lowerTriangularMap X Y d a ≫ Pi.π Y n -
        ∑ k : Fin n, Pi.π X k.val ≫ a n k) ≫ (d n).inv := by
      rw [Preadditive.comp_sub, hs]
    _ = Pi.π X n := by
      rw [lowerTriangularMap_π]
      change ((Pi.π X n ≫ (d n).hom + ∑ k : Fin n, Pi.π X k.val ≫ a n k) -
        ∑ k : Fin n, Pi.π X k.val ≫ a n k) ≫ (d n).inv = _
      rw [add_sub_cancel_right, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original maps are inverse on the target product, checked through every projection. -/
theorem lowerTriangularInverseMap_comp :
    lowerTriangularInverseMap X Y d a ≫ lowerTriangularMap X Y d a = 𝟙 (∏ᶜ Y) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, lowerTriangularMap_π]
  simpa only [Category.id_comp] using lowerTriangularInverseMap_row X Y d a n

/-- The original maps are inverse on the source product by the earned induction identity. -/
theorem lowerTriangularMap_comp_inverse :
    lowerTriangularMap X Y d a ≫ lowerTriangularInverseMap X Y d a = 𝟙 (∏ᶜ X) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, lowerTriangularInverseMap_π]
  simpa only [Category.id_comp] using lowerTriangularMap_inverseRow X Y d a n

/-- The actual countable-product lower-triangular isomorphism, with its prescribed forward map. -/
def lowerTriangularIso : ∏ᶜ X ≅ ∏ᶜ Y where
  hom := lowerTriangularMap X Y d a
  inv := lowerTriangularInverseMap X Y d a
  hom_inv_id := lowerTriangularMap_comp_inverse X Y d a
  inv_hom_id := lowerTriangularInverseMap_comp X Y d a

@[reassoc (attr := simp)]
theorem lowerTriangularIso_hom_π (n : ℕ) :
    (lowerTriangularIso X Y d a).hom ≫ Pi.π Y n =
      Pi.π X n ≫ (d n).hom + ∑ k : Fin n, Pi.π X k.val ≫ a n k :=
  lowerTriangularMap_π X Y d a n

@[reassoc (attr := simp)]
theorem lowerTriangularIso_inv_π (n : ℕ) :
    (lowerTriangularIso X Y d a).inv ≫ Pi.π X n = lowerTriangularInverseRow X Y d a n :=
  lowerTriangularInverseMap_π X Y d a n

end CategoryTheory.Limits.Pi
