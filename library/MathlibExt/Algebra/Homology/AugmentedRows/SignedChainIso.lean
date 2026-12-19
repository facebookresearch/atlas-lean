/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.VerticalDifferential
public import MathlibExt.Algebra.Homology.AugmentedRows.TargetDifferential
public import MathlibExt.Algebra.Homology.AugmentedRows.DegreeIso
public import Mathlib.Tactic.Abel

/-!
# The signed augmented-total cofiber chain isomorphism

The original inclusion has the original differential and one signed
augmentation term. The target inclusion is a chain map. These two
formulas imply that the signed degree charts commute with the cofiber
differential. The chain isomorphism is then assembled from those
degree isomorphisms.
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

private theorem predecessor_sign_smul {X Y : C} (n : ℤ) (f : X ⟶ Y) :
    (n - 1).negOnePow • f = -(n.negOnePow • f) := by
  have h : (n - 1).negOnePow = -n.negOnePow := by
    simpa only [Int.negOnePow_one, mul_neg, mul_one] using Int.negOnePow_sub n 1
  rw [h]
  change (-(n.negOnePow : ℤ)) • f = -((n.negOnePow : ℤ) • f)
  exact neg_smul (n.negOnePow : ℤ) f

/-- The original inclusion has the full differential and signed augmentation cross term. -/
@[reassoc]
theorem originalInclusion_d (n : ℤ) :
    originalInclusion P A ε hε n ≫ (augmentedTotal P A ε hε).d n (n - 1) =
      (originalTotal P).d (n - 1) (n - 1 - 1) ≫
          originalInclusion P A ε hε (n - 1) +
        (n - 1).negOnePow •
          ((totalAugmentation P A ε hε).f (n - 1) ≫ targetInclusion P A ε hε (n - 1)) := by
  change originalInclusion P A ε hε n ≫
      ((augmentedBicomplex P A ε hε).D₁ (ComplexShape.down ℤ) n (n - 1) +
        (augmentedBicomplex P A ε hε).D₂ (ComplexShape.down ℤ) n (n - 1)) =
    ((originalBicomplex P).D₁ (ComplexShape.down ℤ) (n - 1) (n - 1 - 1) +
      (originalBicomplex P).D₂ (ComplexShape.down ℤ) (n - 1) (n - 1 - 1)) ≫
        originalInclusion P A ε hε (n - 1) + _
  rw [Preadditive.comp_add, originalInclusion_D₁, originalInclusion_D₂,
    Preadditive.add_comp]
  abel

/-- The signed degree map commutes with the negative source and positive augmentation terms. -/
@[reassoc]
theorem toCofiber_d (n : ℤ) :
    toCofiber P A ε hε n ≫ (totalCofiber P A ε hε).d n (n - 1) =
      (augmentedTotal P A ε hε).d n (n - 1) ≫ toCofiber P A ε hε (n - 1) := by
  haveI : IsIso (fromCofiber P A ε hε n) := by
    change IsIso (degreeIso P A ε hε n).inv
    infer_instance
  apply (cancel_epi (fromCofiber P A ε hε n)).1
  rw [← Category.assoc, fromCofiber_toCofiber, Category.id_comp]
  apply HomologicalComplex.homotopyCofiber.ext_from_X (totalAugmentation P A ε hε)
    (n - 1) n (by change (n - 1) + 1 = n; omega)
  · have hR : HomologicalComplex.homotopyCofiber.inlX (totalAugmentation P A ε hε)
        (n - 1) n (by change (n - 1) + 1 = n; omega) ≫
        (fromCofiber P A ε hε n ≫
          (augmentedTotal P A ε hε).d n (n - 1) ≫ toCofiber P A ε hε (n - 1)) =
      -((originalTotal P).d (n - 1) (n - 1 - 1) ≫
          HomologicalComplex.homotopyCofiber.inlX (totalAugmentation P A ε hε)
            (n - 1 - 1) (n - 1) (by change (n - 1 - 1) + 1 = n - 1; omega)) +
        (totalAugmentation P A ε hε).f (n - 1) ≫
          HomologicalComplex.homotopyCofiber.inrX (totalAugmentation P A ε hε)
            (n - 1) := by
      rw [← Category.assoc, fromCofiber_inl, CategoryTheory.Linear.units_smul_comp,
        ← Category.assoc, originalInclusion_d, Preadditive.add_comp]
      simp only [Category.assoc, originalInclusion_toCofiber,
        CategoryTheory.Linear.comp_units_smul, CategoryTheory.Linear.units_smul_comp,
        targetInclusion_toCofiber]
      rw [predecessor_sign_smul (n - 1)]
      simp only [smul_add, smul_neg, smul_smul, inv_mul_cancel, one_smul]
    rw [HomologicalComplex.homotopyCofiber.inlX_d (totalAugmentation P A ε hε)
      n (n - 1) (n - 1 - 1) (by change (n - 1) + 1 = n; omega)
      (by change (n - 1 - 1) + 1 = n - 1; omega)]
    simpa only [Preadditive.neg_comp] using hR.symm
  · have hV : targetInclusion P A ε hε n ≫
        (augmentedTotal P A ε hε).d n (n - 1) =
      A.d n (n - 1) ≫ targetInclusion P A ε hε (n - 1) := by
      simpa only [sub_add_cancel] using targetInclusion_d P A ε hε (n - 1)
    rw [HomologicalComplex.homotopyCofiber.inrX_d, ← Category.assoc,
      fromCofiber_inr, ← Category.assoc, hV, Category.assoc, targetInclusion_toCofiber]

/-- The full chain isomorphism is assembled from the signed degree isomorphisms. -/
def chainIso : augmentedTotal P A ε hε ≅ totalCofiber P A ε hε :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso P A ε hε)
    (fun i j hij => by
      have hi : i = j + 1 := by change j + 1 = i at hij; exact hij.symm
      subst i
      simpa only [degreeIso_hom, add_sub_cancel_right] using toCofiber_d P A ε hε (j + 1))

/-- The chain-isomorphism forward component is the signed degree map. -/
@[simp]
theorem chainIso_hom_f (n : ℤ) :
    (chainIso P A ε hε).hom.f n = toCofiber P A ε hε n := rfl

/-- The chain-isomorphism inverse component is the inverse unit projection formula. -/
@[simp]
theorem chainIso_inv_f (n : ℤ) :
    (chainIso P A ε hε).inv.f n = fromCofiber P A ε hε n := rfl

/-- The target chain inclusion corresponds to the second cofiber inclusion. -/
@[reassoc]
theorem targetInclusionChainMap_chainIso_hom :
    targetInclusionChainMap P A ε hε ≫ (chainIso P A ε hε).hom =
      HomologicalComplex.homotopyCofiber.inr (totalAugmentation P A ε hε) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, targetInclusionChainMap_f, chainIso_hom_f,
    targetInclusion_toCofiber, HomologicalComplex.homotopyCofiber.inr_f]

end HomologicalComplex₂.NatRowAugmentation
