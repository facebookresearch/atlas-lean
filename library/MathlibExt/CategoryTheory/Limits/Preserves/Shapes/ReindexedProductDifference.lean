/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ReindexedProductDifference
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Coefficient comparison of reindexed product differences

The product comparison intertwines an additive functor's image of the
difference with the difference defined by the mapped bonds. If the functor
preserves the discrete product diagram, the comparison is an isomorphism.
The module also gives compatibility with family maps, natural coefficient
transformations, and composition of functors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u₂ v₂ u₃ v₃ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {α : Type w}

/-- An additive coefficient maps the difference to identity minus
the image of its shifted product map, before any product comparison.
-/
lemma map_reindexedDifference (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] (r : α → α) (b : ∀ a, X (r a) ⟶ X a) :
    H.map (reindexedDifference X r b) =
      𝟙 (H.obj (∏ᶜ X)) - H.map (Pi.map' r b) := by
  rw [reindexedDifference, H.map_sub, H.map_id]

omit [Preadditive C] [Preadditive D] in
/-- The product comparison retains the mapped shifted bonds.
It is an ordinary comparison square, with no preservation or isomorphism input.
-/
lemma piComparison_reindexedShift (H : C ⥤ D)
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) :
    H.map (Pi.map' r b) ≫ piComparison H X =
      piComparison H X ≫ Pi.map' r (fun a => H.map (b a)) := by
  apply Pi.hom_ext
  intro a
  calc
    (H.map (Pi.map' r b) ≫ piComparison H X) ≫ Pi.π _ a =
        H.map (Pi.map' r b) ≫ H.map (Pi.π X a) := by
      rw [Category.assoc, piComparison_comp_π]
    _ = H.map (Pi.map' r b ≫ Pi.π X a) := (H.map_comp _ _).symm
    _ = H.map (Pi.π X (r a) ≫ b a) := by rw [Pi.map'_comp_π]
    _ = H.map (Pi.π X (r a)) ≫ H.map (b a) := H.map_comp _ _
    _ = (piComparison H X ≫ Pi.map' r (fun a => H.map (b a))) ≫ Pi.π _ a := by
      rw [Category.assoc, Pi.map'_comp_π, ← Category.assoc, piComparison_comp_π]

/-- The product comparison intertwines the mapped difference
with the difference of mapped bonds. Only additivity and the two products occur.
-/
lemma piComparison_reindexedDifference (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) :
    H.map (reindexedDifference X r b) ≫ piComparison H X =
      piComparison H X ≫
        reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)) := by
  simp only [reindexedDifference, Functor.map_sub, Functor.map_id,
    Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    piComparison_reindexedShift H X r b]

omit [Preadditive C] [Preadditive D] in
/-- Family maps retain the coefficient-comparison square.
The particular source and target products are enough; the map is arbitrary.
-/
lemma piComparison_map (H : C ⥤ D) (X Y : α → C)
    [HasProduct X] [HasProduct Y]
    [HasProduct (fun a => H.obj (X a))] [HasProduct (fun a => H.obj (Y a))]
    (a : ∀ i, X i ⟶ Y i) :
    H.map (Pi.map a) ≫ piComparison H Y =
      piComparison H X ≫ Pi.map (fun i => H.map (a i)) := by
  apply Pi.hom_ext
  intro i
  calc
    (H.map (Pi.map a) ≫ piComparison H Y) ≫ Pi.π _ i =
        H.map (Pi.map a) ≫ H.map (Pi.π Y i) := by
      rw [Category.assoc, piComparison_comp_π]
    _ = H.map (Pi.map a ≫ Pi.π Y i) := (H.map_comp _ _).symm
    _ = H.map (Pi.π X i ≫ a i) := by rw [Pi.map_π]
    _ = H.map (Pi.π X i) ≫ H.map (a i) := H.map_comp _ _
    _ = (piComparison H X ≫ Pi.map (fun i => H.map (a i))) ≫ Pi.π _ i := by
      rw [Category.assoc, Pi.map_π, ← Category.assoc, piComparison_comp_π]

omit [Preadditive C] [Preadditive D] in
/-- An arbitrary coefficient transformation retains product comparison at
the product object and each factor; invertibility is unnecessary.
-/
lemma piComparison_natTrans {H G : C ⥤ D} (η : H ⟶ G)
    (X : α → C) [HasProduct X]
    [HasProduct (fun a => H.obj (X a))] [HasProduct (fun a => G.obj (X a))] :
    η.app (∏ᶜ X) ≫ piComparison G X =
      piComparison H X ≫ Pi.map (fun a => η.app (X a)) := by
  apply Pi.hom_ext
  intro a
  calc
    (η.app (∏ᶜ X) ≫ piComparison G X) ≫ Pi.π _ a =
        η.app (∏ᶜ X) ≫ G.map (Pi.π X a) := by
      rw [Category.assoc, piComparison_comp_π]
    _ = H.map (Pi.π X a) ≫ η.app (X a) := (η.naturality (Pi.π X a)).symm
    _ = (piComparison H X ≫ Pi.map (fun a => η.app (X a))) ≫ Pi.π _ a := by
      rw [Category.assoc, Pi.map_π, ← Category.assoc, piComparison_comp_π]

omit [Preadditive C] in
/-- Natural transformations intertwine the mapped difference operators
by naturality of each bond.
-/
lemma reindexedDifference_natTrans {H G : C ⥤ D}
    (η : H ⟶ G) (X : α → C)
    [HasProduct (fun a => H.obj (X a))] [HasProduct (fun a => G.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) :
    reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)) ≫
        Pi.map (fun a => η.app (X a)) =
      Pi.map (fun a => η.app (X a)) ≫
        reindexedDifference (fun a => G.obj (X a)) r (fun a => G.map (b a)) := by
  exact reindexedDifference_map _ _ r _ _ (fun a => η.app (X a))
    (fun a => η.naturality (b a))

/-- Preservation of the discrete product diagram earns an
isomorphism of the mapped difference arrow and the difference of mapped bonds.
The isomorphisms come from product preservation, not from input charts.
-/
def preserves_reindexedDifference_arrowIso (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [PreservesLimit (Discrete.functor X) H]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) :
    Arrow.mk (T := D)
        (H.map (reindexedDifference (C := C) X r b) :
          H.obj (∏ᶜ X) ⟶ H.obj (∏ᶜ X)) ≅
      Arrow.mk (T := D)
        (reindexedDifference (C := D) (fun a => H.obj (X a)) r
          (fun a => H.map (b a)) :
          (∏ᶜ fun a => H.obj (X a)) ⟶ (∏ᶜ fun a => H.obj (X a))) :=
  Arrow.isoMk (PreservesProduct.iso H X) (PreservesProduct.iso H X) (by
    change (PreservesProduct.iso H X).hom ≫
        reindexedDifference (C := D) (fun a => H.obj (X a)) r (fun a => H.map (b a)) =
      H.map (reindexedDifference (C := C) X r b) ≫ (PreservesProduct.iso H X).hom
    rw [PreservesProduct.iso_hom]
    exact (piComparison_reindexedDifference H X r b).symm)

variable {E : Type u₃} [Category.{v₃} E]

omit [Preadditive C] [Preadditive D] in
/-- Two successive coefficient functors retain the ordered product
comparison. This square uses their three particular products, independently
of whether either functor preserves the product.
-/
lemma piComparison_comp_functor (H : C ⥤ D) (G : D ⥤ E)
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasProduct (fun a => (H ⋙ G).obj (X a))] :
    piComparison (H ⋙ G) X =
      G.map (piComparison H X) ≫ piComparison G (fun a => H.obj (X a)) := by
  apply Pi.hom_ext
  intro a
  calc
    piComparison (H ⋙ G) X ≫ Pi.π _ a = G.map (H.map (Pi.π X a)) :=
      piComparison_comp_π (H ⋙ G) X a
    _ = G.map (piComparison H X ≫ Pi.π (fun a => H.obj (X a)) a) := by
      rw [piComparison_comp_π]
    _ = G.map (piComparison H X) ≫ G.map (Pi.π (fun a => H.obj (X a)) a) :=
      G.map_comp _ _
    _ = (G.map (piComparison H X) ≫ piComparison G (fun a => H.obj (X a))) ≫
        Pi.π _ a := by
      rw [Category.assoc, piComparison_comp_π]

end CategoryTheory.Limits.Pi
