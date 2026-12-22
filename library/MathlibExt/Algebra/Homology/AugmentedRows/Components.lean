/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.Augmentation

/-!
# Signed component maps from augmented totals to augmentation cofibers

The target row maps to the second cofiber summand. A positive augmented
row maps to the preceding unaugmented total degree and then the first
cofiber summand, with scalar (n - 1).negOnePow. The reverse map uses the
two projections and the inverse unit. Both constructions act on the
objects of the total and cofiber in each integer degree.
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
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]

/-- The augmentation target is included through the zeroth augmented row. -/
def targetInclusion (n : ℤ) : A.X n ⟶ (augmentedTotal P A ε hε).X n :=
  (augmentedZeroIso P A ε hε n).inv ≫
    (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) n 0 n (by simp)

/-- The unaugmented total in degree n - 1 is included through the positive augmented rows. -/
def originalInclusion (n : ℤ) :
    (originalTotal P).X (n - 1) ⟶ (augmentedTotal P A ε hε).X n :=
  (originalBicomplex P).totalDesc (c₁₂ := ComplexShape.down ℤ)
    (fun p q hpq => by
      cases q with
      | negSucc m => exact 0
      | ofNat m =>
          exact (augmentedOriginalIso P A ε hε p m).inv ≫
            (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) p
              ((m + 1 : ℕ) : ℤ) n (by
                change p + (m : ℤ) = n - 1 at hpq
                change p + ((m + 1 : ℕ) : ℤ) = n
                omega))

/-- The signed map sends augmented target and positive rows to the two cofiber summands. -/
def toCofiber (n : ℤ) :
    (augmentedTotal P A ε hε).X n ⟶ (totalCofiber P A ε hε).X n :=
  (augmentedBicomplex P A ε hε).totalDesc (c₁₂ := ComplexShape.down ℤ)
    (fun p q hpq => by
      cases q with
      | negSucc m => exact 0
      | ofNat m =>
          cases m with
          | zero =>
              have hpn : p = n := by change p + 0 = n at hpq; omega
              exact (augmentedZeroIso P A ε hε p).hom ≫
                eqToHom (congrArg A.X hpn) ≫
                  HomologicalComplex.homotopyCofiber.inrX
                    (totalAugmentation P A ε hε) n
          | succ m =>
              exact (n - 1).negOnePow •
                ((augmentedOriginalIso P A ε hε p m).hom ≫
                  (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p (m : ℤ)
                    (n - 1) (by
                      change p + ((m + 1 : ℕ) : ℤ) = n at hpq
                      change p + (m : ℤ) = n - 1
                      omega) ≫
                    HomologicalComplex.homotopyCofiber.inlX
                      (totalAugmentation P A ε hε) (n - 1) n
                      (by change (n - 1) + 1 = n; omega)))

/-- The reverse map uses the first projection with the inverse unit and the target projection. -/
def fromCofiber (n : ℤ) :
    (totalCofiber P A ε hε).X n ⟶ (augmentedTotal P A ε hε).X n :=
  HomologicalComplex.homotopyCofiber.fstX (totalAugmentation P A ε hε) n (n - 1)
      (by change (n - 1) + 1 = n; omega) ≫
      (((n - 1).negOnePow)⁻¹ • originalInclusion P A ε hε n) +
    HomologicalComplex.homotopyCofiber.sndX (totalAugmentation P A ε hε) n ≫
      targetInclusion P A ε hε n

/-- An unaugmented component includes into its positive augmented component. -/
@[reassoc]
theorem originalInclusion_ι (p : ℤ) (m : ℕ) (n : ℤ)
    (hpq : p + (m : ℤ) = n - 1) :
    (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p (m : ℤ) (n - 1) hpq ≫
        originalInclusion P A ε hε n =
      (augmentedOriginalIso P A ε hε p m).inv ≫
        (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) p
          ((m + 1 : ℕ) : ℤ) n (by change p + ((m + 1 : ℕ) : ℤ) = n; omega) := by
  simp only [originalInclusion, HomologicalComplex₂.ι_totalDesc]
  rfl

/-- The zeroth augmented component maps to the second cofiber summand. -/
@[reassoc]
theorem toCofiber_ι_zero (n : ℤ) :
    (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) n 0 n (by simp) ≫
        toCofiber P A ε hε n =
      (augmentedZeroIso P A ε hε n).hom ≫
        HomologicalComplex.homotopyCofiber.inrX (totalAugmentation P A ε hε) n := by
  simp only [toCofiber, HomologicalComplex₂.ι_totalDesc]
  change (augmentedZeroIso P A ε hε n).hom ≫
    eqToHom (rfl : A.X n = A.X n) ≫
      HomologicalComplex.homotopyCofiber.inrX (totalAugmentation P A ε hε) n = _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A positive augmented component maps to the first cofiber summand with its signed scalar. -/
@[reassoc]
theorem toCofiber_ι_succ (p : ℤ) (m : ℕ) (n : ℤ)
    (hpq : p + ((m + 1 : ℕ) : ℤ) = n) :
    (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) p
        ((m + 1 : ℕ) : ℤ) n hpq ≫ toCofiber P A ε hε n =
      (n - 1).negOnePow •
        ((augmentedOriginalIso P A ε hε p m).hom ≫
          (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p (m : ℤ)
            (n - 1) (by change p + (m : ℤ) = n - 1; omega) ≫
            HomologicalComplex.homotopyCofiber.inlX (totalAugmentation P A ε hε)
              (n - 1) n (by change (n - 1) + 1 = n; omega)) := by
  simp only [toCofiber, HomologicalComplex₂.ι_totalDesc]
  rfl

/-- The first cofiber summand reads the inverse-signed unaugmented inclusion. -/
@[reassoc]
theorem fromCofiber_inl (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inlX (totalAugmentation P A ε hε)
        (n - 1) n (by change (n - 1) + 1 = n; omega) ≫ fromCofiber P A ε hε n =
      (((n - 1).negOnePow)⁻¹ • originalInclusion P A ε hε n) := by
  dsimp only [fromCofiber]
  rw [Preadditive.comp_add]
  rw [← Category.assoc, HomologicalComplex.homotopyCofiber.inlX_fstX,
    Category.id_comp, ← Category.assoc, HomologicalComplex.homotopyCofiber.inlX_sndX,
    zero_comp, add_zero]

/-- The second cofiber summand reads the target-row inclusion. -/
@[reassoc]
theorem fromCofiber_inr (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX (totalAugmentation P A ε hε) n ≫
        fromCofiber P A ε hε n = targetInclusion P A ε hε n := by
  dsimp only [fromCofiber]
  rw [Preadditive.comp_add]
  rw [← Category.assoc, HomologicalComplex.homotopyCofiber.inrX_fstX,
    zero_comp, ← Category.assoc, HomologicalComplex.homotopyCofiber.inrX_sndX,
    Category.id_comp, zero_add]

end HomologicalComplex₂.NatRowAugmentation
