/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionPrefix

/-!
# Reindexing original finite-resolution prefixes

Every original prefix above the fixed resolution width is isomorphic to the
same unbounded-input original total. Reindexing between two such cuts is the
actual native restriction. Its forward and inverse maps retain the original
prefix projection and satisfy the same depth-composition law.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (N : ℕ) (htop : ∀ p q : ℤ, (N : ℤ) ≤ q → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "diag" => productTotalNatDiagonal M
local notation "early" => productTotalNatEarlier M
local notation "rows" => productTotalNatDifferential_rows M hneg

/-- **Actual cut isomorphism.** For $N\le L\le L'$, the native restriction from
prefix $L'$ to prefix $L$ is an isomorphism. Its source and target are the actual
original prefix complexes, with no replacement model.

Source: derived here. -/
def finiteResolutionPrefixCutIso (L L' : ℕ) (hL : N ≤ L) (hLL' : L ≤ L') :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    countableProductPrefix K X χ diag early rows L' ≅
      countableProductPrefix K X χ diag early rows L := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  letI := productTotalFiniteResolutionRestriction_isIso M hneg N htop L L' hL hLL'
  exact asIso (countableProductPrefixRestriction K X χ diag early rows L L' hLL')

/-- **The cut comparison is the original restriction.** The forward map of
this isomorphism retains the exact native prefix restriction.

Source: derived here. -/
lemma finiteResolutionPrefixCutIso_hom (L L' : ℕ) (hL : N ≤ L) (hLL' : L ≤ L') :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (finiteResolutionPrefixCutIso M hneg N htop L L' hL hLL').hom =
      countableProductPrefixRestriction K X χ diag early rows L L' hLL' := rfl

/-- **Original total projection under cut reindexing.** Projection to the
larger prefix followed by the computed cut isomorphism is exactly the original
projection to the smaller prefix.

Source: derived here. -/
lemma finiteResolutionPrefixCutIso_projection (L L' : ℕ) (hL : N ≤ L) (hLL' : L ≤ L') :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    countableProductPrefixProjection K X χ diag early rows L' ≫
        (finiteResolutionPrefixCutIso M hneg N htop L L' hL hLL').hom =
      countableProductPrefixProjection K X χ diag early rows L :=
  countableProductPrefixProjection_restriction K X χ diag early rows L L' hLL'

/-- **Inverse cut reindexing retains the original projection.** The original
smaller projection followed by the computed inverse is the original larger
projection, by cancellation of the actual cut isomorphism.

Source: derived here. -/
lemma finiteResolutionPrefixCutIso_inverse_projection
    (L L' : ℕ) (hL : N ≤ L) (hLL' : L ≤ L') :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    countableProductPrefixProjection K X χ diag early rows L ≫
        (finiteResolutionPrefixCutIso M hneg N htop L L' hL hLL').inv =
      countableProductPrefixProjection K X χ diag early rows L' := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  rw [← finiteResolutionPrefixCutIso_projection M hneg N htop L L' hL hLL',
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Composition of actual cut comparisons.** For $N\le L\le L'\le L''$,
reindexing through the intermediate original prefix equals the original direct
restriction, including its computed inverse isomorphism data.

Source: derived here. -/
lemma finiteResolutionPrefixCutIso_comp
    (L L' L'' : ℕ) (hL : N ≤ L) (hLL' : L ≤ L') (hL'L'' : L' ≤ L'') :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    finiteResolutionPrefixCutIso M hneg N htop L' L'' (le_trans hL hLL') hL'L'' ≪≫
        finiteResolutionPrefixCutIso M hneg N htop L L' hL hLL' =
      finiteResolutionPrefixCutIso M hneg N htop L L'' hL (le_trans hLL' hL'L'') := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  apply Iso.ext
  exact countableProductPrefixRestriction_comp K X χ diag early rows L L' L'' hLL' hL'L''

end HomologicalComplex₂
