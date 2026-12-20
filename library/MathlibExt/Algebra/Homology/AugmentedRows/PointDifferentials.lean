/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.Basic

/-!
# Differential identities for augmented row coordinates

The coordinate isomorphisms commute with the horizontal differentials.
Along the row direction, a positive augmented row has the original row
differential, while the differential from row one to row zero is the
augmentation. The inverse coordinate maps satisfy the corresponding
transport identities.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)

/-- Original point coordinates commute with horizontal differentials. -/
@[reassoc]
theorem originalPointIso_hom_horizontal (i j : ℤ) (m : ℕ) :
    (originalPointIso P i m).hom ≫ (P.X m).d i j =
      ((originalBicomplex P).d i j).f (m : ℤ) ≫ (originalPointIso P j m).hom := by
  exact (P.extendXIso ComplexShape.embeddingDownNatToInt
    (rfl : (m : ℤ) = m)).hom.comm i j

/-- Target point coordinates commute with the target complex differential. -/
@[reassoc]
theorem augmentedZeroIso_hom_horizontal (i j : ℤ) :
    (augmentedZeroIso P A ε hε i).hom ≫ A.d i j =
      ((augmentedBicomplex P A ε hε).d i j).f 0 ≫
        (augmentedZeroIso P A ε hε j).hom := by
  exact ((rows P A ε hε).extendXIso ComplexShape.embeddingDownNatToInt
    (rfl : (0 : ℤ) = 0)).hom.comm i j

/-- Positive augmented coordinates commute with the original horizontal differential. -/
@[reassoc]
theorem augmentedOriginalIso_hom_horizontal (i j : ℤ) (m : ℕ) :
    (augmentedOriginalIso P A ε hε i m).hom ≫
        ((originalBicomplex P).d i j).f (m : ℤ) =
      ((augmentedBicomplex P A ε hε).d i j).f ((m + 1 : ℕ) : ℤ) ≫
        (augmentedOriginalIso P A ε hε j m).hom := by
  let e :=
    (rows P A ε hε).extendXIso ComplexShape.embeddingDownNatToInt
        (rfl : ((m + 1 : ℕ) : ℤ) = m + 1) ≪≫
      (P.extendXIso ComplexShape.embeddingDownNatToInt (rfl : (m : ℤ) = m)).symm
  exact e.hom.comm i j

/-- Inverse target coordinates transport the horizontal target differential. -/
@[reassoc]
theorem augmentedZeroIso_inv_horizontal (i j : ℤ) :
    (augmentedZeroIso P A ε hε i).inv ≫
        ((augmentedBicomplex P A ε hε).d i j).f 0 =
      A.d i j ≫ (augmentedZeroIso P A ε hε j).inv := by
  apply (cancel_mono (augmentedZeroIso P A ε hε j).hom).1
  simp only [Category.assoc, ← augmentedZeroIso_hom_horizontal,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Inverse positive coordinates transport the original horizontal differential. -/
@[reassoc]
theorem augmentedOriginalIso_inv_horizontal (i j : ℤ) (m : ℕ) :
    (augmentedOriginalIso P A ε hε i m).inv ≫
        ((augmentedBicomplex P A ε hε).d i j).f ((m + 1 : ℕ) : ℤ) =
      ((originalBicomplex P).d i j).f (m : ℤ) ≫
        (augmentedOriginalIso P A ε hε j m).inv := by
  apply (cancel_mono (augmentedOriginalIso P A ε hε j m).hom).1
  simp only [Category.assoc, ← augmentedOriginalIso_hom_horizontal,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Positive augmented row differentials correspond to original row differentials. -/
@[reassoc]
theorem augmentedOriginalIso_hom_vertical (p : ℤ) (m k : ℕ) :
    ((augmentedBicomplex P A ε hε).X p).d
        ((m + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) ≫
      (augmentedOriginalIso P A ε hε p k).hom =
        (augmentedOriginalIso P A ε hε p m).hom ≫
          ((originalBicomplex P).X p).d (m : ℤ) (k : ℤ) := by
  have h := congrArg (fun f => f.f p)
    ((rows P A ε hε).extend_d_eq ComplexShape.embeddingDownNatToInt
      (rfl : ((m + 1 : ℕ) : ℤ) = m + 1)
      (rfl : ((k + 1 : ℕ) : ℤ) = k + 1))
  have h' := congrArg (fun f => f.f p)
    (P.extend_d_eq ComplexShape.embeddingDownNatToInt
      (rfl : (m : ℤ) = m) (rfl : (k : ℤ) = k))
  simp only [HomologicalComplex.comp_f, ChainComplex.augment_d_succ_succ] at h
  simp only [HomologicalComplex.comp_f] at h'
  change _ ≫ ((augmentedSuccIso P A ε hε p k).hom ≫
      (originalPointIso P p k).inv) =
    ((augmentedSuccIso P A ε hε p m).hom ≫
      (originalPointIso P p m).inv) ≫ _
  rw [h, h']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Inverse positive coordinates transport the row differential. -/
@[reassoc]
theorem augmentedOriginalIso_inv_vertical (p : ℤ) (m k : ℕ) :
    (augmentedOriginalIso P A ε hε p m).inv ≫
        ((augmentedBicomplex P A ε hε).X p).d
          ((m + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) =
      ((originalBicomplex P).X p).d (m : ℤ) (k : ℤ) ≫
        (augmentedOriginalIso P A ε hε p k).inv := by
  apply (cancel_mono (augmentedOriginalIso P A ε hε p k).hom).1
  simp only [Category.assoc, augmentedOriginalIso_hom_vertical,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The augmented differential from row one to zero is the supplied augmentation. -/
@[reassoc]
theorem augmentedOriginalIso_inv_augmentation (p : ℤ) :
    (augmentedOriginalIso P A ε hε p 0).inv ≫
        ((augmentedBicomplex P A ε hε).X p).d 1 0 =
      (originalPointIso P p 0).hom ≫ ε.f p ≫
        (augmentedZeroIso P A ε hε p).inv := by
  have h := congrArg (fun f => f.f p)
    ((rows P A ε hε).extend_d_eq ComplexShape.embeddingDownNatToInt
      (rfl : (1 : ℤ) = 1) (rfl : (0 : ℤ) = 0))
  simp only [HomologicalComplex.comp_f, ChainComplex.augment_d_one_zero] at h
  change ((originalPointIso P p 0).hom ≫
      (augmentedSuccIso P A ε hε p 0).inv) ≫ _ = _
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end HomologicalComplex₂.NatRowAugmentation
