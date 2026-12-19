/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionSupport
public import MathlibExt.Algebra.Homology.ProductTotalNatRows
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence
public import MathlibExt.CategoryTheory.Preadditive.FiniteSupportedPrefix

/-!
# Original prefix comparisons under finite resolution width

The two resolution-coordinate support conditions leave the original input
coordinate unbounded. Every prefix of width at least $N$ is an isomorphism of
the original product-total complex, not only a local homology comparison.
Consequently its original bonding maps and homology maps are isomorphisms.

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

/-- **The actual original product-family tail is zero.** At every integer
$n$, factors with $r\ge N$ are the unop of cells killed by the upper resolution
support. The original input index $n-r$ has no lower bound.

Source: derived here. -/
include htop in
lemma productTotalNatFamily_isZero_of_finite_resolution_width
    (n : ℤ) (r : ℕ) (hr : N ≤ r) : IsZero (productTotalNatFamily M n r) :=
  (htop (n - (r : ℤ)) (r : ℤ) (by exact_mod_cast hr)).unop

/-- **Original finite prefix term isomorphism.** For $L\ge N$, the degree-$n$
original prefix projection is the hom of the computed product-term isomorphism.
Its inverse is the original finite zero extension.

Source: derived here. -/
def productTotalFiniteResolutionPrefixTermIso (L : ℕ) (hL : N ≤ L) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    K.X n ≅ ∏ᶜ (fun r : Fin L => productTotalNatFamily M n r.val) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  exact χ n ≪≫ Pi.finiteSupportedPrefixIso (X n) L
    (fun r hr => productTotalNatFamily_isZero_of_finite_resolution_width M N htop n r
      (le_trans hL hr))

/-- **The original prefix projection, unchanged.** The computed term
isomorphism has exactly the actual prefix projection as its forward map.

Source: derived here. -/
lemma productTotalFiniteResolutionPrefixTermIso_hom (L : ℕ) (hL : N ≤ L) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (productTotalFiniteResolutionPrefixTermIso M hneg N htop L hL n).hom =
      (countableProductPrefixProjection K X χ diag early rows L).f n := rfl

/-- **The whole original prefix projection is invertible.** The uniform upper
resolution bound makes every component of a prefix $L\ge N$ invertible, hence
makes the actual original complex projection an isomorphism.

Source: derived here. -/
lemma productTotalFiniteResolutionPrefix_isIso (L : ℕ) (hL : N ≤ L) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    IsIso (countableProductPrefixProjection K X χ diag early rows L) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  haveI : ∀ i : ℤ, IsIso ((countableProductPrefixProjection K X χ diag early rows L).f i) :=
    fun i => by
      rw [← productTotalFiniteResolutionPrefixTermIso_hom M hneg N htop L hL i]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Every ordinary homology prefix projection is invertible.** Apply the
native homology functor to the actual complex isomorphism, in any integer degree.

Source: derived here. -/
lemma productTotalFiniteResolutionPrefix_homology_isIso
    (L : ℕ) (hL : N ≤ L) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    IsIso (homologyMap (countableProductPrefixProjection K X χ diag early rows L) n) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  letI := productTotalFiniteResolutionPrefix_isIso M hneg N htop L hL
  infer_instance

/-- **Original bonding maps beyond the resolution width are invertible.**
For $N\le L\le L'$, the actual bonding map is the composite of the two original
prefix comparisons, so no stabilization premise is added.

Source: derived here. -/
lemma productTotalFiniteResolutionRestriction_isIso
    (L L' : ℕ) (hL : N ≤ L) (hLL' : L ≤ L') :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    IsIso (countableProductPrefixRestriction K X χ diag early rows L L' hLL') := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  letI := productTotalFiniteResolutionPrefix_isIso M hneg N htop L hL
  letI := productTotalFiniteResolutionPrefix_isIso M hneg N htop L' (le_trans hL hLL')
  have h := countableProductPrefixProjection_restriction K X χ diag early rows L L' hLL'
  have hρ : countableProductPrefixRestriction K X χ diag early rows L L' hLL' =
      (asIso (countableProductPrefixProjection K X χ diag early rows L')).inv ≫
        countableProductPrefixProjection K X χ diag early rows L := by
    apply (cancel_epi (countableProductPrefixProjection K X χ diag early rows L')).1
    simp only [← Category.assoc, Iso.hom_inv_id_assoc]
    exact h
  rw [hρ]
  infer_instance

end HomologicalComplex₂
