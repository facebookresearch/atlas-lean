/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.Components

/-!
# Degree isomorphisms of augmented totals and augmentation cofibers

The signed component maps are inverse in both orders. The proof checks
the two cofiber summands and the negative, zeroth and positive augmented
rows. The factors are the unit (n - 1).negOnePow and its group inverse.
Only an isomorphism of the objects in each degree is constructed.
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

/-- The unaugmented-total inclusion maps to the signed first cofiber summand. -/
@[reassoc]
theorem originalInclusion_toCofiber (n : ℤ) :
    originalInclusion P A ε hε n ≫ toCofiber P A ε hε n =
      (n - 1).negOnePow • HomologicalComplex.homotopyCofiber.inlX
        (totalAugmentation P A ε hε) (n - 1) n
        (by change (n - 1) + 1 = n; omega) := by
  apply HomologicalComplex₂.total.hom_ext (K := originalBicomplex P)
    (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  cases q with
  | negSucc m =>
      exact (originalPoint_negative P p (Int.negSucc m) (by omega)).eq_of_src _ _
  | ofNat m =>
      simp only [Int.ofNat_eq_natCast] at hpq ⊢
      rw [← Category.assoc, originalInclusion_ι, Category.assoc, toCofiber_ι_succ]
      simp only [CategoryTheory.Linear.comp_units_smul, Category.assoc,
        Iso.inv_hom_id_assoc]

/-- The target-row inclusion maps to the second cofiber summand. -/
@[reassoc]
theorem targetInclusion_toCofiber (n : ℤ) :
    targetInclusion P A ε hε n ≫ toCofiber P A ε hε n =
      HomologicalComplex.homotopyCofiber.inrX (totalAugmentation P A ε hε) n := by
  dsimp only [targetInclusion]
  rw [Category.assoc, toCofiber_ι_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Mapping from the cofiber to the augmented total and back fixes the cofiber degree. -/
@[reassoc]
theorem fromCofiber_toCofiber (n : ℤ) :
    fromCofiber P A ε hε n ≫ toCofiber P A ε hε n = 𝟙 _ := by
  apply HomologicalComplex.homotopyCofiber.ext_from_X
    (totalAugmentation P A ε hε) (n - 1) n
    (by change (n - 1) + 1 = n; omega)
  · rw [← Category.assoc, fromCofiber_inl,
      CategoryTheory.Linear.units_smul_comp, originalInclusion_toCofiber, smul_smul]
    simp
  · rw [← Category.assoc, fromCofiber_inr, targetInclusion_toCofiber]
    exact (Category.comp_id _).symm

/-- Mapping from the augmented total to the cofiber and back fixes the augmented degree. -/
@[reassoc]
theorem toCofiber_fromCofiber (n : ℤ) :
    toCofiber P A ε hε n ≫ fromCofiber P A ε hε n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext (K := augmentedBicomplex P A ε hε)
    (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  cases q with
  | negSucc m =>
      exact (augmentedPoint_negative P A ε hε p (Int.negSucc m) (by omega)).eq_of_src _ _
  | ofNat m =>
      cases m with
      | zero =>
          have hpn : p = n := by change p + 0 = n at hpq; omega
          subst p
          let rowInclusion :=
            (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) n 0 n hpq
          change rowInclusion ≫ (toCofiber P A ε hε n ≫ fromCofiber P A ε hε n) =
            rowInclusion ≫ 𝟙 ((augmentedTotal P A ε hε).X n)
          calc
            _ = (rowInclusion ≫ toCofiber P A ε hε n) ≫ fromCofiber P A ε hε n :=
              (Category.assoc rowInclusion (toCofiber P A ε hε n) (fromCofiber P A ε hε n)).symm
            _ = _ := by
              dsimp only [rowInclusion]
              rw [toCofiber_ι_zero, Category.assoc, fromCofiber_inr]
              simp only [targetInclusion, Category.assoc, Iso.hom_inv_id_assoc,
                Category.comp_id]
      | succ m =>
          simp only [Int.ofNat_eq_natCast] at hpq ⊢
          rw [← Category.assoc, toCofiber_ι_succ, CategoryTheory.Linear.units_smul_comp]
          simp only [Category.assoc, fromCofiber_inl,
            CategoryTheory.Linear.comp_units_smul, smul_smul]
          simp only [mul_inv_cancel, one_smul]
          rw [originalInclusion_ι]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]

/-- The degree isomorphism uses the signed map and its genuine inverse. -/
def degreeIso (n : ℤ) :
    (augmentedTotal P A ε hε).X n ≅ (totalCofiber P A ε hε).X n where
  hom := toCofiber P A ε hε n
  inv := fromCofiber P A ε hε n
  hom_inv_id := toCofiber_fromCofiber P A ε hε n
  inv_hom_id := fromCofiber_toCofiber P A ε hε n

/-- The degree isomorphism has the stated signed component map. -/
@[simp] theorem degreeIso_hom (n : ℤ) :
    (degreeIso P A ε hε n).hom = toCofiber P A ε hε n := rfl

/-- The degree isomorphism inverse has the stated projection formula. -/
@[simp] theorem degreeIso_inv (n : ℤ) :
    (degreeIso P A ε hε n).inv = fromCofiber P A ε hε n := rfl

end HomologicalComplex₂.NatRowAugmentation
