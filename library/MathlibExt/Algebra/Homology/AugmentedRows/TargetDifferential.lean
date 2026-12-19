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
# The target row as a subcomplex of the augmented total

The differential out of augmented row zero to row minus one is zero.
The horizontal differential on row zero is the target differential.
Consequently the target-row inclusion is a chain map into the
constructed augmented total.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)

/-- The negative target row of the extension forces its incoming row differential to be zero. -/
theorem augmented_vertical_zero_row (p : ℤ) :
    ((augmentedBicomplex P A ε hε).X p).d 0 (-1) = 0 :=
  (augmentedPoint_negative P A ε hε p (-1) (by omega)).eq_of_tgt _ _

variable [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]

/-- The target inclusion commutes with the augmented total differential. -/
@[reassoc]
theorem targetInclusion_d (n : ℤ) :
    targetInclusion P A ε hε (n + 1) ≫ (augmentedTotal P A ε hε).d (n + 1) n =
      A.d (n + 1) n ≫ targetInclusion P A ε hε n := by
  let B := augmentedBicomplex P A ε hε
  have h₁ : B.d₁ (ComplexShape.down ℤ) (n + 1) 0 n =
      (B.d (n + 1) n).f 0 ≫ B.ιTotal (ComplexShape.down ℤ) n 0 n (by simp) := by
    rw [HomologicalComplex₂.d₁_eq (K := B) (c₁₂ := ComplexShape.down ℤ)
      (i₁ := n + 1) (i₁' := n) (by change n + 1 = n + 1; rfl) 0 n (by simp)]
    change (1 : ℤˣ) • _ = _
    simp only [one_smul]
  have h₂ : B.d₂ (ComplexShape.down ℤ) (n + 1) 0 n = 0 := by
    rw [HomologicalComplex₂.d₂_eq (K := B) (c₁₂ := ComplexShape.down ℤ)
      (i₁ := n + 1) (i₂ := (0 : ℤ)) (i₂' := (-1 : ℤ))
      (by change (-1 : ℤ) + 1 = 0; rfl) n (by omega)]
    rw [augmented_vertical_zero_row P A ε hε (n + 1), zero_comp, smul_zero]
  have hι : B.ιTotal (ComplexShape.down ℤ) (n + 1) 0 (n + 1) (by simp) ≫
      (B.total (ComplexShape.down ℤ)).d (n + 1) n =
        (B.d (n + 1) n).f 0 ≫ B.ιTotal (ComplexShape.down ℤ) n 0 n (by simp) := by
    change B.ιTotal (ComplexShape.down ℤ) (n + 1) 0 (n + 1) (by simp) ≫
      (B.D₁ (ComplexShape.down ℤ) (n + 1) n + B.D₂ (ComplexShape.down ℤ) (n + 1) n) = _
    rw [Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁ (K := B) (c₁₂ := ComplexShape.down ℤ)
        (n + 1) n (n + 1) 0 (by simp),
      HomologicalComplex₂.ι_D₂ (K := B) (c₁₂ := ComplexShape.down ℤ)
        (n + 1) n (n + 1) 0 (by simp), h₁, h₂, add_zero]
  dsimp only [targetInclusion]
  rw [Category.assoc, hι, ← Category.assoc, augmentedZeroIso_inv_horizontal,
    Category.assoc]

/-- The augmentation target is included as a chain complex in the augmented total. -/
def targetInclusionChainMap : A ⟶ augmentedTotal P A ε hε :=
  ChainComplex.ofHom (targetInclusion P A ε hε) (targetInclusion_d P A ε hε)

/-- The target chain map has the previously constructed target-row component. -/
@[simp]
theorem targetInclusionChainMap_f (n : ℤ) :
    (targetInclusionChainMap P A ε hε).f n = targetInclusion P A ε hε n := rfl

end HomologicalComplex₂.NatRowAugmentation
