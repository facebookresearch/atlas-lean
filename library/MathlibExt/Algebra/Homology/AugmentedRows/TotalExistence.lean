/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.Basic
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Diagonal coproducts of augmented natural-number rows

An augmented diagonal in degree n consists of the target A.X n and the
unaugmented diagonal in degree n - 1. Negative rows are zero. Hence its
coproduct exists when the unaugmented total exists and these two objects
have a binary biproduct. The proof constructs the cofan and its universal
map; it assumes no additional infinite coproduct or augmented total.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]

/-- The total of the unaugmented extended row bicomplex. -/
abbrev originalTotal : ChainComplex C ℤ :=
  (originalBicomplex P).total (ComplexShape.down ℤ)

/-- The integer pairs on the augmented diagonal of degree n. -/
abbrev Diagonal (n : ℤ) := {pq : ℤ × ℤ // pq.1 + pq.2 = n}

/-- The component family on this augmented diagonal. -/
abbrev diagonalFamily (n : ℤ) (d : Diagonal n) : C :=
  ((augmentedBicomplex P A ε hε).X d.val.1).X d.val.2

section SingleDiagonal

variable (n : ℤ)
  [HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]

/-- Each augmented component maps into the unaugmented total and target biproduct. -/
def diagonalInj :
    ∀ d : Diagonal n,
      diagonalFamily P A ε hε n d ⟶ (originalTotal P).X (n - 1) ⊞ A.X n
  | ⟨⟨p, q⟩, hpq⟩ => by
      cases q with
      | negSucc m => exact 0
      | ofNat m =>
          cases m with
          | zero =>
              have hpn : p = n := by change p + 0 = n at hpq; omega
              exact (augmentedZeroIso P A ε hε p).hom ≫
                eqToHom (congrArg A.X hpn) ≫ biprod.inr
          | succ m =>
              exact (augmentedOriginalIso P A ε hε p m).hom ≫
                (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p (m : ℤ)
                  (n - 1) (by
                    change p + ((m + 1 : ℕ) : ℤ) = n at hpq
                    show p + (m : ℤ) = n - 1
                    omega) ≫ biprod.inl

/-- The cofan with the biproduct of the unaugmented diagonal and augmentation target as apex. -/
def diagonalCofan : Cofan (diagonalFamily P A ε hε n) :=
  Cofan.mk ((originalTotal P).X (n - 1) ⊞ A.X n) (diagonalInj P A ε hε n)

/-- A competing augmented cofan supplies a morphism on every unaugmented diagonal component. -/
def originalLeg (s : Cofan (diagonalFamily P A ε hε n)) :
    ∀ (p q : ℤ) (hpq : p + q = n - 1), ((originalBicomplex P).X p).X q ⟶ s.pt
  | p, q, hpq => by
      cases q with
      | negSucc m => exact 0
      | ofNat m =>
          exact (augmentedOriginalIso P A ε hε p m).inv ≫
            s.inj ⟨⟨p, ((m + 1 : ℕ) : ℤ)⟩, by
              change p + (m : ℤ) = n - 1 at hpq
              omega⟩

/-- The unaugmented total assembles the positive-row legs of the competing cofan. -/
def originalDesc (s : Cofan (diagonalFamily P A ε hε n)) :
    (originalTotal P).X (n - 1) ⟶ s.pt :=
  (originalBicomplex P).totalDesc (originalLeg P A ε hε n s)

/-- The zeroth augmented component supplies the target leg of the competing cofan. -/
def targetDesc (s : Cofan (diagonalFamily P A ε hε n)) : A.X n ⟶ s.pt :=
  (augmentedZeroIso P A ε hε n).inv ≫ s.inj ⟨⟨n, 0⟩, by simp⟩

/-- The competing cofan receives the morphism determined by its positive and zeroth rows. -/
def diagonalDesc (s : Cofan (diagonalFamily P A ε hε n)) :
    (originalTotal P).X (n - 1) ⊞ A.X n ⟶ s.pt :=
  biprod.desc (originalDesc P A ε hε n s) (targetDesc P A ε hε n s)

/-- The universal morphism has the prescribed value on each augmented diagonal component. -/
theorem diagonalInj_desc (s : Cofan (diagonalFamily P A ε hε n)) (d : Diagonal n) :
    diagonalInj P A ε hε n d ≫ diagonalDesc P A ε hε n s = s.inj d := by
  rcases d with ⟨⟨p, q⟩, hpq⟩
  cases q with
  | negSucc m =>
      exact (augmentedPoint_negative P A ε hε p (Int.negSucc m) (by omega)).eq_of_src _ _
  | ofNat m =>
      cases m with
      | zero =>
          have hpn : p = n := by change p + 0 = n at hpq; omega
          subst p
          dsimp only [diagonalInj, Nat.casesAuxOn]
          simp only [diagonalDesc, targetDesc, Category.assoc,
            eqToHom_refl, Category.id_comp, biprod.inr_desc, Iso.hom_inv_id_assoc] <;> rfl
      | succ m =>
          dsimp only [diagonalInj, Nat.casesAuxOn]
          simp only [diagonalDesc, Category.assoc, biprod.inl_desc,
            originalDesc, HomologicalComplex₂.ι_totalDesc]
          dsimp only [originalLeg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc] <;> rfl

/-- No other morphism from the diagonal biproduct has all the prescribed component values. -/
theorem diagonalDesc_unique (s : Cofan (diagonalFamily P A ε hε n))
    (f : (originalTotal P).X (n - 1) ⊞ A.X n ⟶ s.pt)
    (hf : ∀ d, diagonalInj P A ε hε n d ≫ f = s.inj d) :
    f = diagonalDesc P A ε hε n s := by
  apply biprod.hom_ext'
  · apply HomologicalComplex₂.total.hom_ext (K := originalBicomplex P)
      (c₁₂ := ComplexShape.down ℤ)
    intro p q hpq
    cases q with
    | negSucc m =>
        exact (originalPoint_negative P p (Int.negSucc m) (by omega)).eq_of_src _ _
    | ofNat m =>
        let d : Diagonal n := ⟨⟨p, ((m + 1 : ℕ) : ℤ)⟩, by
          change p + (m : ℤ) = n - 1 at hpq
          omega⟩
        have h := (hf d).trans (diagonalInj_desc P A ε hε n s d).symm
        have h' := congrArg
          (fun g => (augmentedOriginalIso P A ε hε p m).inv ≫ g) h
        dsimp only [d, diagonalInj, Nat.casesAuxOn] at h'
        simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h'
  · let d : Diagonal n := ⟨⟨n, 0⟩, by simp⟩
    have h := (hf d).trans (diagonalInj_desc P A ε hε n s d).symm
    have h' := congrArg (fun g => (augmentedZeroIso P A ε hε n).inv ≫ g) h
    dsimp only [d, diagonalInj, Nat.casesAuxOn] at h'
    simpa only [Category.assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_assoc] using h'

/-- The diagonal biproduct satisfies the complete coproduct universal property. -/
def diagonalIsColimit : IsColimit (diagonalCofan P A ε hε n) :=
  Cofan.IsColimit.mk _
    (diagonalDesc P A ε hε n)
    (diagonalInj_desc P A ε hε n)
    (diagonalDesc_unique P A ε hε n)

end SingleDiagonal

variable [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]

/-- The augmented total exists from the unaugmented total and the indicated binary biproducts. -/
instance augmentedHasTotal :
    (augmentedBicomplex P A ε hε).HasTotal (ComplexShape.down ℤ) := by
  change ∀ n : ℤ, HasCoproduct (diagonalFamily P A ε hε n)
  intro n
  exact HasColimit.mk
    ⟨diagonalCofan P A ε hε n, diagonalIsColimit P A ε hε n⟩

/-- The total complex of the augmented rows, with existence obtained from its diagonal cofans. -/
abbrev augmentedTotal : ChainComplex C ℤ :=
  (augmentedBicomplex P A ε hε).total (ComplexShape.down ℤ)

/-- Every augmented total degree is the biproduct of the preceding unaugmented degree and target. -/
def augmentedDegreeBiprodIso (n : ℤ) :
    (augmentedTotal P A ε hε).X n ≅ (originalTotal P).X (n - 1) ⊞ A.X n :=
  IsColimit.coconePointUniqueUpToIso
    ((augmentedBicomplex P A ε hε).toGradedObject.isColimitCofanMapObj
      (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)) n)
    (diagonalIsColimit P A ε hε n)

end HomologicalComplex₂.NatRowAugmentation
