/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.HorizontalDifferential

/-!
# The augmentation term in the vertical differential

The positive augmented rows reproduce the original row differential.
At original row zero, the new differential to the target contributes
the total augmentation with the integer tensor sign. Thus the original
total inclusion has a precise vertical cross term.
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

private theorem original_nonzero_totalAugmentation_at (p q n : ℤ)
    (hq : q ≠ 0) (hpq : p + q = n) :
    (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p q n hpq ≫
        (totalAugmentation P A ε hε).f n = 0 := by
  subst n
  exact original_nonzero_totalAugmentation P A ε hε p q hq

/-- The vertical differential has the original part and the signed augmentation term. -/
@[reassoc]
theorem originalInclusion_D₂ (n : ℤ) :
    originalInclusion P A ε hε n ≫
        (augmentedBicomplex P A ε hε).D₂ (ComplexShape.down ℤ) n (n - 1) =
      (originalBicomplex P).D₂ (ComplexShape.down ℤ) (n - 1) (n - 1 - 1) ≫
          originalInclusion P A ε hε (n - 1) +
        (n - 1).negOnePow •
          ((totalAugmentation P A ε hε).f (n - 1) ≫ targetInclusion P A ε hε (n - 1)) := by
  apply HomologicalComplex₂.total.hom_ext (K := originalBicomplex P)
    (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  cases q with
  | negSucc m =>
      exact (originalPoint_negative P p (Int.negSucc m) (by omega)).eq_of_src _ _
  | ofNat m =>
      cases m with
      | zero =>
          have hp : p = n - 1 := by change p + 0 = n - 1 at hpq; omega
          subst p
          have hv : (augmentedOriginalIso P A ε hε (n - 1) 0).inv ≫
              ((augmentedBicomplex P A ε hε).X (n - 1)).d 1 0 =
            (originalPointIso P (n - 1) 0).hom ≫ ε.f (n - 1) ≫
              (augmentedZeroIso P A ε hε (n - 1)).inv :=
            augmentedOriginalIso_inv_augmentation P A ε hε (n - 1)
          have hL : (originalBicomplex P).ιTotal (ComplexShape.down ℤ)
              (n - 1) 0 (n - 1) hpq ≫
              (originalInclusion P A ε hε n ≫
                (augmentedBicomplex P A ε hε).D₂ (ComplexShape.down ℤ) n (n - 1)) =
            (n - 1).negOnePow •
              ((originalPointIso P (n - 1) 0).hom ≫ ε.f (n - 1) ≫
                targetInclusion P A ε hε (n - 1)) := by
            rw [← Category.assoc, originalInclusion_ι, Category.assoc,
              HomologicalComplex₂.ι_D₂ (K := augmentedBicomplex P A ε hε)
                (c₁₂ := ComplexShape.down ℤ) n (n - 1) (n - 1) 1 (by omega)]
            rw [HomologicalComplex₂.d₂_eq (K := augmentedBicomplex P A ε hε)
              (c₁₂ := ComplexShape.down ℤ) (i₁ := n - 1) (i₂ := (1 : ℤ))
              (i₂' := (0 : ℤ)) (by change (0 : ℤ) + 1 = 1; rfl)
              (n - 1) (by simp)]
            change (augmentedOriginalIso P A ε hε (n - 1) 0).inv ≫
              ((n - 1).negOnePow • _) = _
            rw [CategoryTheory.Linear.comp_units_smul]
            congr 1
            dsimp only [targetInclusion]
            rw [← Category.assoc, hv]
            simp only [Category.assoc]
          have hD : (originalBicomplex P).ιTotal (ComplexShape.down ℤ)
              (n - 1) 0 (n - 1) hpq ≫
              (originalBicomplex P).D₂ (ComplexShape.down ℤ)
                (n - 1) (n - 1 - 1) = 0 := by
            rw [HomologicalComplex₂.ι_D₂ (K := originalBicomplex P)
              (c₁₂ := ComplexShape.down ℤ) (n - 1) (n - 1 - 1) (n - 1) 0 hpq]
            rw [HomologicalComplex₂.d₂_eq (K := originalBicomplex P)
              (c₁₂ := ComplexShape.down ℤ) (i₁ := n - 1) (i₂ := (0 : ℤ))
              (i₂' := (-1 : ℤ)) (by change (-1 : ℤ) + 1 = 0; rfl)
              (n - 1 - 1) (by omega)]
            have hd : ((originalBicomplex P).X (n - 1)).d 0 (-1) = 0 :=
              (originalPoint_negative P (n - 1) (-1) (by omega)).eq_of_tgt _ _
            rw [hd, zero_comp, smul_zero]
          rw [Preadditive.comp_add, ← Category.assoc, hD, zero_comp,
            CategoryTheory.Linear.comp_units_smul, ← Category.assoc,
            original_zero_totalAugmentation, zero_add]
          simpa only [Category.assoc] using hL
      | succ m =>
          have hv : (augmentedOriginalIso P A ε hε p (m + 1)).inv ≫
              ((augmentedBicomplex P A ε hε).X p).d
                ((m + 2 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) =
            ((originalBicomplex P).X p).d ((m + 1 : ℕ) : ℤ) (m : ℤ) ≫
              (augmentedOriginalIso P A ε hε p m).inv :=
            augmentedOriginalIso_inv_vertical P A ε hε p (m + 1) m
          have hL : (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p
              ((m + 1 : ℕ) : ℤ) (n - 1) hpq ≫
              (originalInclusion P A ε hε n ≫
                (augmentedBicomplex P A ε hε).D₂ (ComplexShape.down ℤ) n (n - 1)) =
            p.negOnePow • (((originalBicomplex P).X p).d
              ((m + 1 : ℕ) : ℤ) (m : ℤ) ≫
                (augmentedOriginalIso P A ε hε p m).inv ≫
                  (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ)
                    p ((m + 1 : ℕ) : ℤ) (n - 1) (by omega)) := by
            rw [← Category.assoc, originalInclusion_ι, Category.assoc,
              HomologicalComplex₂.ι_D₂ (K := augmentedBicomplex P A ε hε)
                (c₁₂ := ComplexShape.down ℤ) n (n - 1) p ((m + 2 : ℕ) : ℤ) (by omega)]
            rw [HomologicalComplex₂.d₂_eq (K := augmentedBicomplex P A ε hε)
              (c₁₂ := ComplexShape.down ℤ) (i₁ := p) (i₂ := ((m + 2 : ℕ) : ℤ))
              (i₂' := ((m + 1 : ℕ) : ℤ)) (by change _ + 1 = _; omega)
              (n - 1) (by omega)]
            change (augmentedOriginalIso P A ε hε p (m + 1)).inv ≫
              (p.negOnePow • _) = _
            rw [CategoryTheory.Linear.comp_units_smul]
            congr 1
            rw [← Category.assoc, hv, Category.assoc]
          have hR : (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p
              ((m + 1 : ℕ) : ℤ) (n - 1) hpq ≫
              ((originalBicomplex P).D₂ (ComplexShape.down ℤ)
                (n - 1) (n - 1 - 1) ≫ originalInclusion P A ε hε (n - 1)) =
            p.negOnePow • (((originalBicomplex P).X p).d
              ((m + 1 : ℕ) : ℤ) (m : ℤ) ≫
                (augmentedOriginalIso P A ε hε p m).inv ≫
                  (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ)
                    p ((m + 1 : ℕ) : ℤ) (n - 1) (by omega)) := by
            rw [← Category.assoc,
              HomologicalComplex₂.ι_D₂ (K := originalBicomplex P)
                (c₁₂ := ComplexShape.down ℤ) (n - 1) (n - 1 - 1)
                  p ((m + 1 : ℕ) : ℤ) hpq]
            rw [HomologicalComplex₂.d₂_eq (K := originalBicomplex P)
              (c₁₂ := ComplexShape.down ℤ) (i₁ := p) (i₂ := ((m + 1 : ℕ) : ℤ))
              (i₂' := (m : ℤ)) (by change _ + 1 = _; omega)
              (n - 1 - 1) (by omega)]
            rw [CategoryTheory.Linear.units_smul_comp, Category.assoc, originalInclusion_ι]
          have haug : (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p
              ((m + 1 : ℕ) : ℤ) (n - 1) hpq ≫
                (totalAugmentation P A ε hε).f (n - 1) = 0 :=
            original_nonzero_totalAugmentation_at P A ε hε p
              ((m + 1 : ℕ) : ℤ) (n - 1) (by omega) hpq
          rw [Preadditive.comp_add, CategoryTheory.Linear.comp_units_smul,
            ← Category.assoc, haug, zero_comp, smul_zero, add_zero]
          exact hL.trans hR.symm

end HomologicalComplex₂.NatRowAugmentation
