/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.ShortExactSequence
public import MathlibExt.Algebra.Homology.AugmentedRows.ChainNaturality

/-!
# Compatible maps of augmentation short exact sequences

A compatible augmentation square maps the target, augmented total and
shifted original total. The signed original-coordinate formula for the
projection proves the second sequence square; target-inclusion
naturality proves the first. The resulting morphism retains the
original order of both the row and target maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {P Q R : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B D : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B} {ζ : R.X 0 ⟶ D}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0} {hζ : R.d 1 0 ≫ ζ = 0}
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex R).HasTotal (ComplexShape.down ℤ)]

/-- The shifted original-total map has the preceding original-total components. -/
def shiftedOriginalMap (u : P ⟶ Q) :
    HomologicalComplex.cofiberShift (originalTotal P) ⟶
      HomologicalComplex.cofiberShift (originalTotal Q) :=
  ChainComplex.ofHom (fun n => (originalTotalMap u).f (n - 1)) (by
    intro n
    change (originalTotalMap u).f ((n + 1) - 1) ≫
        (-(originalTotal Q).d ((n + 1) - 1) (n - 1)) =
      (-(originalTotal P).d ((n + 1) - 1) (n - 1)) ≫
        (originalTotalMap u).f (n - 1)
    rw [Preadditive.comp_neg, Preadditive.neg_comp, (originalTotalMap u).comm])

/-- The shifted original-total map reads the original map one degree earlier. -/
@[simp]
theorem shiftedOriginalMap_f (u : P ⟶ Q) (n : ℤ) :
    (shiftedOriginalMap u).f n = (originalTotalMap u).f (n - 1) := rfl

/-- The shifted projection is natural under a compatible augmentation square. -/
@[reassoc]
theorem shiftedOriginalProjection_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    augmentedTotalMap (hε := hε) (hδ := hδ) u v w ≫
        shiftedOriginalProjection Q B δ hδ =
      shiftedOriginalProjection P A ε hε ≫ shiftedOriginalMap u := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, shiftedOriginalProjection_f, shiftedOriginalMap_f,
    CategoryTheory.Linear.comp_units_smul, CategoryTheory.Linear.units_smul_comp]
  rw [originalRetraction_naturality]

/-- A compatible square gives a morphism of the augmentation short complexes. -/
def augmentationSequenceMap (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    augmentedSequence P A ε hε ⟶ augmentedSequence Q B δ hδ :=
  ShortComplex.homMk v
    (augmentedTotalMap (hε := hε) (hδ := hδ) u v w)
    (shiftedOriginalMap u)
    (targetInclusionChainMap_naturality u v w)
    (shiftedOriginalProjection_naturality u v w)

/-- The first sequence component is the given augmentation-target map. -/
@[simp]
theorem augmentationSequenceMap_τ₁ (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    (augmentationSequenceMap (hε := hε) (hδ := hδ) u v w).τ₁ = v := rfl

/-- The middle sequence component is the compatible augmented-total map. -/
@[simp]
theorem augmentationSequenceMap_τ₂ (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    (augmentationSequenceMap (hε := hε) (hδ := hδ) u v w).τ₂ =
      augmentedTotalMap (hε := hε) (hδ := hδ) u v w := rfl

/-- The third sequence component is the shifted original-total map. -/
@[simp]
theorem augmentationSequenceMap_τ₃ (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    (augmentationSequenceMap (hε := hε) (hδ := hδ) u v w).τ₃ =
      shiftedOriginalMap u := rfl

/-- Shifted original-total maps preserve identities. -/
@[simp]
theorem shiftedOriginalMap_id : shiftedOriginalMap (𝟙 P) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [shiftedOriginalMap_f, originalTotalMap_id, HomologicalComplex.id_f]

/-- Shifted original-total maps compose in row-map order. -/
theorem shiftedOriginalMap_comp (u : P ⟶ Q) (u' : Q ⟶ R) :
    shiftedOriginalMap (u ≫ u') = shiftedOriginalMap u ≫ shiftedOriginalMap u' := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [shiftedOriginalMap_f, originalTotalMap_comp, HomologicalComplex.comp_f]

end HomologicalComplex₂.NatRowAugmentation
