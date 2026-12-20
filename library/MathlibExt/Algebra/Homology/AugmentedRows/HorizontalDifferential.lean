/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.PointDifferentials
public import MathlibExt.Algebra.Homology.AugmentedRows.Components

/-!
# Horizontal differentials of the original-total inclusion

The original-total inclusion shifts the row index by one. Its horizontal
part commutes with this shift because the positive-row coordinates are
chain isomorphisms in the horizontal index. The proof checks each
original diagonal summand, including the zero negative rows.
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

/-- The original inclusion commutes with the horizontal total differential. -/
@[reassoc]
theorem originalInclusion_D₁ (n : ℤ) :
    originalInclusion P A ε hε n ≫
        (augmentedBicomplex P A ε hε).D₁ (ComplexShape.down ℤ) n (n - 1) =
      (originalBicomplex P).D₁ (ComplexShape.down ℤ) (n - 1) (n - 1 - 1) ≫
        originalInclusion P A ε hε (n - 1) := by
  apply HomologicalComplex₂.total.hom_ext (K := originalBicomplex P)
    (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  cases q with
  | negSucc m =>
      exact (originalPoint_negative P p (Int.negSucc m) (by omega)).eq_of_src _ _
  | ofNat m =>
      have hL : (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p (m : ℤ)
          (n - 1) hpq ≫
          (originalInclusion P A ε hε n ≫
            (augmentedBicomplex P A ε hε).D₁ (ComplexShape.down ℤ) n (n - 1)) =
        ((originalBicomplex P).d p (p - 1)).f (m : ℤ) ≫
          (augmentedOriginalIso P A ε hε (p - 1) m).inv ≫
            (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) (p - 1)
              ((m + 1 : ℕ) : ℤ) (n - 1) (by omega) := by
        rw [← Category.assoc, originalInclusion_ι, Category.assoc,
          HomologicalComplex₂.ι_D₁ (K := augmentedBicomplex P A ε hε)
            (c₁₂ := ComplexShape.down ℤ) n (n - 1) p ((m + 1 : ℕ) : ℤ) (by omega)]
        rw [HomologicalComplex₂.d₁_eq (K := augmentedBicomplex P A ε hε)
          (c₁₂ := ComplexShape.down ℤ) (i₁ := p) (i₁' := p - 1)
          (by change (p - 1) + 1 = p; omega)
          ((m + 1 : ℕ) : ℤ) (n - 1) (by omega)]
        change (augmentedOriginalIso P A ε hε p m).inv ≫
          ((1 : ℤˣ) • _) = _
        rw [one_smul, ← Category.assoc, augmentedOriginalIso_inv_horizontal,
          Category.assoc]
      have hR : (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p (m : ℤ)
          (n - 1) hpq ≫
          ((originalBicomplex P).D₁ (ComplexShape.down ℤ)
              (n - 1) (n - 1 - 1) ≫ originalInclusion P A ε hε (n - 1)) =
        ((originalBicomplex P).d p (p - 1)).f (m : ℤ) ≫
          (augmentedOriginalIso P A ε hε (p - 1) m).inv ≫
            (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) (p - 1)
              ((m + 1 : ℕ) : ℤ) (n - 1) (by omega) := by
        rw [← Category.assoc,
          HomologicalComplex₂.ι_D₁ (K := originalBicomplex P)
            (c₁₂ := ComplexShape.down ℤ) (n - 1) (n - 1 - 1) p (m : ℤ) hpq]
        rw [HomologicalComplex₂.d₁_eq (K := originalBicomplex P)
          (c₁₂ := ComplexShape.down ℤ) (i₁ := p) (i₁' := p - 1)
          (by change (p - 1) + 1 = p; omega) (m : ℤ) (n - 1 - 1) (by omega)]
        simp only [one_smul]
        rw [Category.assoc, originalInclusion_ι]
      exact hL.trans hR.symm

end HomologicalComplex₂.NatRowAugmentation
