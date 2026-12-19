/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.ChainNaturality

/-!
# Isomorphisms of augmentation models

An isomorphism of the original natural-number row complexes and an
isomorphism of their targets, compatible with the augmentations, give
isomorphisms of the augmented rows and both total models. Conjugating
the augmented-total isomorphism by the signed chain charts gives the
corresponding cofiber isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P Q : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0}

/-- A compatible model isomorphism induces an isomorphism of the augmented rows. -/
def rowsIso (e : P ≅ Q) (a : A ≅ B) (w : e.hom.f 0 ≫ δ = ε ≫ a.hom) :
    rows P A ε hε ≅ rows Q B δ hδ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => by
      cases m with
      | zero => exact a
      | succ m =>
          exact (HomologicalComplex.eval (ChainComplex C ℤ) (ComplexShape.down ℕ) m).mapIso e)
    (fun i j hij => by
      have hi : i = j + 1 := by change j + 1 = i at hij; exact hij.symm
      subst i
      cases j with
      | zero => exact w
      | succ m => exact e.hom.comm (m + 1) m)

/-- The forward augmented-row isomorphism is the compatible row map. -/
theorem rowsIso_hom (e : P ≅ Q) (a : A ≅ B)
    (w : e.hom.f 0 ≫ δ = ε ≫ a.hom) :
    (rowsIso (hε := hε) (hδ := hδ) e a w).hom =
      rowsMap (hε := hε) (hδ := hδ) e.hom a.hom w := by
  apply HomologicalComplex.hom_ext
  intro m
  cases m <;> rfl

/-- Compatibility of isomorphic augmentation models also holds for the inverse maps. -/
theorem inverseAugmentationSquare (e : P ≅ Q) (a : A ≅ B)
    (w : e.hom.f 0 ≫ δ = ε ≫ a.hom) :
    e.inv.f 0 ≫ ε = δ ≫ a.inv := by
  haveI : IsIso (e.hom.f 0) := by
    change IsIso
      ((HomologicalComplex.eval (ChainComplex C ℤ) (ComplexShape.down ℕ) 0).mapIso e).hom
    infer_instance
  apply (cancel_epi (e.hom.f 0)).1
  have he : e.hom.f 0 ≫ e.inv.f 0 = 𝟙 _ :=
    congrArg (fun f : P ⟶ P => f.f 0) e.hom_inv_id
  rw [← Category.assoc, he, Category.id_comp, ← Category.assoc, w, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

variable [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]

/-- The original total isomorphism is obtained from the original row isomorphism. -/
def originalModelIso (e : P ≅ Q) : originalTotal P ≅ originalTotal Q where
  hom := originalTotalMap e.hom
  inv := originalTotalMap e.inv
  hom_inv_id := by rw [← originalTotalMap_comp, Iso.hom_inv_id, originalTotalMap_id]
  inv_hom_id := by rw [← originalTotalMap_comp, Iso.inv_hom_id, originalTotalMap_id]

/-- Compatible isomorphic augmentation models give an augmented-total isomorphism. -/
def augmentedModelIso (e : P ≅ Q) (a : A ≅ B)
    (w : e.hom.f 0 ≫ δ = ε ≫ a.hom) :
    augmentedTotal P A ε hε ≅ augmentedTotal Q B δ hδ where
  hom := augmentedTotalMap (hε := hε) (hδ := hδ) e.hom a.hom w
  inv := augmentedTotalMap (hε := hδ) (hδ := hε) e.inv a.inv
    (inverseAugmentationSquare e a w)
  hom_inv_id := by
    rw [← augmentedTotalMap_comp, Iso.hom_inv_id, Iso.hom_inv_id, augmentedTotalMap_id]
  inv_hom_id := by
    rw [← augmentedTotalMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, augmentedTotalMap_id]

/-- The cofiber isomorphism is the conjugate of the augmented-total model isomorphism. -/
def cofiberModelIso (e : P ≅ Q) (a : A ≅ B)
    (w : e.hom.f 0 ≫ δ = ε ≫ a.hom) :
    totalCofiber P A ε hε ≅ totalCofiber Q B δ hδ :=
  (chainIso P A ε hε).symm ≪≫ augmentedModelIso e a w ≪≫ chainIso Q B δ hδ

/-- The forward cofiber model isomorphism is the cofiber map of the compatible square. -/
theorem cofiberModelIso_hom (e : P ≅ Q) (a : A ≅ B)
    (w : e.hom.f 0 ≫ δ = ε ≫ a.hom) :
    (cofiberModelIso (hε := hε) (hδ := hδ) e a w).hom =
      cofiberMap (hε := hε) (hδ := hδ) e.hom a.hom w := by
  change (chainIso P A ε hε).inv ≫
    (augmentedTotalMap (hε := hε) (hδ := hδ) e.hom a.hom w ≫
      (chainIso Q B δ hδ).hom) = _
  exact (cofiberMap_eq_chainIso_conjugate e.hom a.hom w).symm

/-- The augmented-total model isomorphism commutes with the signed cofiber charts. -/
theorem augmentedModelIso_chainIso (e : P ≅ Q) (a : A ≅ B)
    (w : e.hom.f 0 ≫ δ = ε ≫ a.hom) :
    (augmentedModelIso (hε := hε) (hδ := hδ) e a w).hom ≫ (chainIso Q B δ hδ).hom =
      (chainIso P A ε hε).hom ≫ (cofiberModelIso (hε := hε) (hδ := hδ) e a w).hom := by
  rw [cofiberModelIso_hom]
  exact chainIso_hom_naturality e.hom a.hom w

end HomologicalComplex₂.NatRowAugmentation
