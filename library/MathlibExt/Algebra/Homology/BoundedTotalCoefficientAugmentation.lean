/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BoundedTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.RowZeroTotalAugmentationToOriginal

/-!
# The original augmentation under total coefficient comparison

The canonical total coefficient comparison carries the actual row-zero
augmentation to the row-zero augmentation formed after applying the additive
coefficient functor. This equality retains the original maps at resolution
degree zero and their zero values in every other resolution degree.

After unop, $F$ of the actual product-total coaugmentation followed by the
coefficient chart is the original product-total coaugmentation of the mapped
bicomplex. No mapped augmentation square is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
variable (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

/-- **The original coefficient row augmentation.** Its underlying
complex map is $F^{\mathrm{op}}$ of the original $\alpha$.

Source: derived here.
-/
include α in
def mappedOriginalRowAugmentation :
    (mappedOriginalBicomplex F M).flip.X 0 ⟶ (F.op.mapHomologicalComplex (.down ℤ)).obj A :=
  (F.op.mapHomologicalComplex (.down ℤ)).map α

/-- **The coefficient row augmentation has the original boundary-zero
property.** This follows by applying the additive complex functor to the
actual original equation $d\alpha=0$.

Source: derived here.
-/
include w in
lemma mappedOriginalRowAugmentation_condition :
    (mappedOriginalBicomplex F M).flip.d 1 0 ≫ mappedOriginalRowAugmentation F M A α = 0 := by
  change (F.op.mapHomologicalComplex (.down ℤ)).map (M.flip.d 1 0) ≫
    (F.op.mapHomologicalComplex (.down ℤ)).map α = 0
  rw [← Functor.map_comp, w, Functor.map_zero]

/-- **The canonical comparison retains the actual original row-zero
augmentation.** Every original total summand gives the same row map after
comparison and coefficient transport.

Source: derived here.
-/
lemma totalCoefficientComparison_rowZeroAugmentation [M.HasTotal (.down ℤ)]
    [(mappedOriginalBicomplex F M).HasTotal (.down ℤ)] :
    totalCoefficientComparison F.op (.down ℤ) M ≫
        (F.op.mapHomologicalComplex (.down ℤ)).map (rowZeroTotalAugmentationToOriginal M A α w) =
      rowZeroTotalAugmentationToOriginal (mappedOriginalBicomplex F M)
        ((F.op.mapHomologicalComplex (.down ℤ)).obj A) (mappedOriginalRowAugmentation F M A α)
          (mappedOriginalRowAugmentation_condition F M A α w) := by
  ext n
  change totalCoefficientComponent F.op (.down ℤ) M n ≫
    F.op.map ((rowZeroTotalAugmentationToOriginal M A α w).f n) = _
  apply total.hom_ext
  intro p q hpq
  rw [← Category.assoc, totalCoefficientComponent_injection, ← F.op.map_comp]
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by change p + 0 = n at hpq; omega
    subst p
    rw [ι_rowZeroTotalAugmentationToOriginal, ι_rowZeroTotalAugmentationToOriginal]
    rfl
  · rw [ι_rowZeroTotalAugmentationToOriginal_ne_zero M A α w p q n hq hpq,
      ι_rowZeroTotalAugmentationToOriginal_ne_zero (mappedOriginalBicomplex F M)
        ((F.op.mapHomologicalComplex (.down ℤ)).obj A) (mappedOriginalRowAugmentation F M A α)
          (mappedOriginalRowAugmentation_condition F M A α w) p q n hq hpq, F.op.map_zero]

variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
variable (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))

/-- **The actual mapped coaugmentation is the original mapped total
coaugmentation.** On bounded support the earned coefficient isomorphism
carries $F$ of the original total coaugmentation to the same original
coaugmentation formed from the mapped cells and row map.

Source: derived here.
-/
lemma boundedOriginalProductTotalCoefficientIso_augmentation :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
    letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
      productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
        (mappedOriginalBicomplex_negative F M hneg) bound (mappedOriginalBicomplex_below F M bound hbelow)
    (F.mapHomologicalComplex (.up ℤ)).map
        ((unopFunctor C (.down ℤ)).map (rowZeroTotalAugmentationToOriginal M A α w).op) ≫
        (boundedOriginalProductTotalCoefficientIso F M hneg bound hbelow).hom =
      (unopFunctor D (.down ℤ)).map
        (rowZeroTotalAugmentationToOriginal (mappedOriginalBicomplex F M)
          ((F.op.mapHomologicalComplex (.down ℤ)).obj A) (mappedOriginalRowAugmentation F M A α)
            (mappedOriginalRowAugmentation_condition F M A α w)).op := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
      (mappedOriginalBicomplex_negative F M hneg) bound (mappedOriginalBicomplex_below F M bound hbelow)
  have h := totalCoefficientComparison_rowZeroAugmentation F M A α w
  have hu := congrArg (fun f => (unopFunctor D (.down ℤ)).map f.op) h
  simpa only [op_comp, Functor.map_comp] using hu

end HomologicalComplex₂
