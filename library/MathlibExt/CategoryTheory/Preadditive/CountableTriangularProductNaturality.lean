/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProduct
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Naturality of countable lower-triangular product isomorphisms

The original triangular map and its earned inverse commute with family morphisms
whose diagonal and earlier-row entries commute. An additive functor preserving
ONLY the two specified products transports that same Iso and its inverse rows
through native product comparisons. No new inverse recursion is constructed.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

section Families

variable (X Y X' Y' : ℕ → C) [HasProduct X] [HasProduct Y]
  [HasProduct X'] [HasProduct Y']
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)
  (d' : ∀ n, X' n ≅ Y' n) (a' : ∀ n, (k : Fin n) → X' k.val ⟶ Y' n)
  (x : ∀ n, X n ⟶ X' n) (y : ∀ n, Y n ⟶ Y' n)
  (hd : ∀ n, x n ≫ (d' n).hom = (d n).hom ≫ y n)
  (ha : ∀ n (k : Fin n), x k.val ≫ a' n k = a n k ≫ y n)

include hd ha

/-- The original finite row is natural under the commuting coefficient data. -/
@[reassoc]
theorem lowerTriangularRow_naturality (n : ℕ) :
    Pi.map x ≫ lowerTriangularRow X' Y' d' a' n =
      lowerTriangularRow X Y d a n ≫ y n := by
  calc
    _ = (Pi.π X n ≫ x n) ≫ (d' n).hom +
        ∑ k : Fin n, (Pi.π X k.val ≫ x k.val) ≫ a' n k := by
      simp only [lowerTriangularRow, Preadditive.comp_add, Preadditive.comp_sum,
        Pi.map_π_assoc, Category.assoc]
    _ = (Pi.π X n ≫ (d n).hom) ≫ y n +
        ∑ k : Fin n, (Pi.π X k.val ≫ a n k) ≫ y n := by
      simp only [Category.assoc, hd, ha]
    _ = _ := by simp only [lowerTriangularRow, Preadditive.add_comp, Preadditive.sum_comp]

/-- Native product projections promote the actual row equations to full-map naturality. -/
theorem lowerTriangularMap_naturality :
    Pi.map x ≫ lowerTriangularMap X' Y' d' a' =
      lowerTriangularMap X Y d a ≫ Pi.map y := by
  apply Pi.hom_ext
  intro n
  simpa only [Category.assoc, lowerTriangularMap_π, lowerTriangularMap_π_assoc,
    Pi.map_π, Pi.map_π_assoc] using
    lowerTriangularRow_naturality X Y X' Y' d a d' a' x y hd ha n

/-- The SAME earned inverse is natural, by Iso cancellation and the forward square. -/
theorem lowerTriangularInverseMap_naturality :
    Pi.map y ≫ lowerTriangularInverseMap X' Y' d' a' =
      lowerTriangularInverseMap X Y d a ≫ Pi.map x := by
  apply (cancel_epi (lowerTriangularIso X Y d a).hom).mp
  change (lowerTriangularIso X Y d a).hom ≫
      (Pi.map y ≫ (lowerTriangularIso X' Y' d' a').inv) =
    (lowerTriangularIso X Y d a).hom ≫ ((lowerTriangularIso X Y d a).inv ≫ Pi.map x)
  simp only [Iso.hom_inv_id_assoc]
  have hs : Pi.map x ≫ (lowerTriangularIso X' Y' d' a').hom =
      (lowerTriangularIso X Y d a).hom ≫ Pi.map y :=
    lowerTriangularMap_naturality X Y X' Y' d a d' a' x y hd ha
  rw [← Category.assoc, ← hs, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original recursively earned inverse rows retain the same family coefficient maps. -/
@[reassoc]
theorem lowerTriangularInverseRow_naturality (n : ℕ) :
    Pi.map y ≫ lowerTriangularInverseRow X' Y' d' a' n =
      lowerTriangularInverseRow X Y d a n ≫ x n := by
  have h := congrArg (fun f => f ≫ Pi.π X' n)
    (lowerTriangularInverseMap_naturality X Y X' Y' d a d' a' x y hd ha)
  simpa only [Category.assoc, lowerTriangularInverseMap_π, lowerTriangularInverseMap_π_assoc,
    Pi.map_π, Pi.map_π_assoc] using h

end Families

section AdditiveTarget

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (X Y : ℕ → C) [HasProduct X] [HasProduct Y]
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)
  (H : C ⥤ D) [H.Additive]
  [PreservesLimit (Discrete.functor X) H] [PreservesLimit (Discrete.functor Y) H]

local notation "HX" => fun n => H.obj (X n)
local notation "HY" => fun n => H.obj (Y n)
local notation "Hd" => fun n => H.mapIso (d n)
local notation "Ha" => fun n k => H.map (a n k)

local instance : HasProduct HX := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ X)) (fun n => H.map (Pi.π X n)),
    isLimitOfHasProductOfPreservesLimit H X⟩
local instance : HasProduct HY := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ Y)) (fun n => H.map (Pi.π Y n)),
    isLimitOfHasProductOfPreservesLimit H Y⟩

/-- Additivity and the original product projection equations transport every finite row. -/
@[reassoc]
theorem lowerTriangularRow_map_product (n : ℕ) :
    (PreservesProduct.iso H X).hom ≫ lowerTriangularRow HX HY Hd Ha n =
      H.map (lowerTriangularRow X Y d a n) := by
  simp only [lowerTriangularRow, Preadditive.comp_add, Preadditive.comp_sum,
    PreservesProduct.iso_hom, piComparison_comp_π_assoc, Functor.mapIso_hom,
    H.map_add, H.map_sum, H.map_comp]

/-- The original triangular map commutes with only the TWO native product comparisons. -/
theorem lowerTriangularMap_map_product :
    H.map (lowerTriangularMap X Y d a) ≫ (PreservesProduct.iso H Y).hom =
      (PreservesProduct.iso H X).hom ≫ lowerTriangularMap HX HY Hd Ha := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
    ← H.map_comp, lowerTriangularMap_π]
  simpa only [Category.assoc, lowerTriangularMap_π] using
    (lowerTriangularRow_map_product X Y d a H n).symm

/-- The full Iso equality uses the already constructed inverse, with no new recursion. -/
theorem lowerTriangularIso_map_product :
    H.mapIso (lowerTriangularIso X Y d a) ≪≫ PreservesProduct.iso H Y =
      PreservesProduct.iso H X ≪≫ lowerTriangularIso HX HY Hd Ha := by
  apply Iso.ext
  exact lowerTriangularMap_map_product X Y d a H

/-- Taking inverses of the computed Iso equality gives the actual inverse-map square. -/
theorem lowerTriangularInverseMap_map_product :
    (PreservesProduct.iso H Y).inv ≫ H.map (lowerTriangularInverseMap X Y d a) =
      lowerTriangularInverseMap HX HY Hd Ha ≫ (PreservesProduct.iso H X).inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv, lowerTriangularIso] using
    congrArg (fun e => e.inv) (lowerTriangularIso_map_product X Y d a H)

/-- The recursively earned inverse rows transport through the original target product Iso. -/
@[reassoc]
theorem lowerTriangularInverseRow_map_product (n : ℕ) :
    (PreservesProduct.iso H Y).inv ≫ H.map (lowerTriangularInverseRow X Y d a n) =
      lowerTriangularInverseRow HX HY Hd Ha n := by
  have hp : (PreservesProduct.iso H X).inv ≫ H.map (Pi.π X n) = Pi.π HX n := by
    rw [← piComparison_comp_π H X n, ← PreservesProduct.iso_hom]
    exact Iso.inv_hom_id_assoc _ _
  calc
    _ = ((PreservesProduct.iso H Y).inv ≫ H.map (lowerTriangularInverseMap X Y d a)) ≫
        H.map (Pi.π X n) := by
      rw [Category.assoc, ← H.map_comp, lowerTriangularInverseMap_π]
    _ = (lowerTriangularInverseMap HX HY Hd Ha ≫ (PreservesProduct.iso H X).inv) ≫
        H.map (Pi.π X n) := by rw [lowerTriangularInverseMap_map_product X Y d a H]
    _ = _ := by rw [Category.assoc, hp, lowerTriangularInverseMap_π]

end AdditiveTarget

end CategoryTheory.Limits.Pi
