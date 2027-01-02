/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.AbstractKunneth
public import MathlibExt.AlgebraicGeometry.BettiKunneth.CohomologicalDimension

/-!
# The Künneth isomorphism for compact Hausdorff spaces

Let `p₁ : W ⟶ X` and `p₂ : W ⟶ Y` satisfy `HasFibreSections`, as the two projections of a product of
Hausdorff spaces do, with `W` and `Y` compact Hausdorff. If the constant sheaf of `X` has no
cohomology above degree `d`, then the cup products of inverse images give an isomorphism from the
sum of the `Hⁱ(X) ⊗ Hⁿ⁻ⁱ(Y)` for `i ≤ d` to `Hⁿ(W)`, for rational coefficients and every integer `n`
(`HasFibreSections.bijective_cupMap`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite CategoryTheory.Abelian
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.AlgebraicGeometry.BettiFunctoriality
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {X Y W : TopCat.{0}} {p₁ : W ⟶ X} {p₂ : W ⟶ Y}

/-- **Künneth for compact Hausdorff spaces.** Let `p₁ : W ⟶ X` and `p₂ : W ⟶ Y` satisfy
`HasFibreSections`, with `W` and `Y` compact Hausdorff, and assume that the constant sheaf of `X`
has no cohomology above degree `d`. For every integer `n`, the map sending `a ⊗ b`, with `a` of
degree `i ≤ d` on `X` and `b` of degree `n - i` on `Y`, to the cup product of their inverse images
on `W` is bijective onto the classes of degree `n` on `W`. -/
theorem HasFibreSections.bijective_cupMap [CompactSpace W] [T2Space W] [CompactSpace Y] [T2Space Y]
    (h : HasFibreSections p₁ p₂) {d : ℕ} (hd : NoCohAbove (rationalConstantSheaf X) d) (n : ℤ) :
    Function.Bijective (cupMap ℚ (pb p₁).mapDerivedCategory (pb p₂).mapDerivedCategory
      (unitIso (pb p₁) (unitPb p₁)) (unitIso (pb p₂) (unitPb p₂)) d n) := by
  refine BettiKunneth.bijective_cupMap (pb p₂) (pb p₁) (unitPb p₁) (unitPb p₂) d hd (fun F => ?_) n
  obtain ⟨I, G, i, p, w, hI, hS⟩ := exists_injSeq F
  exact ⟨I, G, i, p, w, hS, fun k e => Ext.eq_zero_of_injective e,
    fun k => h.bijective_edgeMap (splitByCovers_of_injective I) k⟩

/-- A category with an abelian structure and a compatible rational linear structure. -/
structure LinearAbelian where
  /-- The objects. -/
  carrier : Type 1
  /-- The morphisms. -/
  cat : Category.{0} carrier
  /-- The abelian structure. -/
  ab : Abelian carrier
  /-- The linear structure. -/
  lin : Linear ℚ carrier

/-- The abelian category `𝒳` with the structures found by instance search. -/
abbrev LinearAbelian.of (𝒳 : Type 1) [c : Category.{0} 𝒳] [a : Abelian 𝒳] [l : Linear ℚ 𝒳] :
    LinearAbelian :=
  ⟨𝒳, c, a, l⟩

/-- The statement of `HasFibreSections.bijective_cupMap` for categories, objects and functors equal
to the ones there, and for any linear map with the values of the cup product map on pure tensors.
With the equalities as hypotheses, the kernel checks them one at a time instead of unfolding derived
categories. -/
theorem HasFibreSections.bijective_of_eq [CompactSpace W] [T2Space W] [CompactSpace Y] [T2Space Y]
    (h : HasFibreSections p₁ p₂) {d : ℕ} (hd : NoCohAbove (rationalConstantSheaf X) d) (n : ℤ)
    {𝒳 𝒴 𝒲 : Type 1} [cX : Category.{0} 𝒳] [cY : Category.{0} 𝒴] [cW : Category.{0} 𝒲]
    [aX : Abelian 𝒳] [aY : Abelian 𝒴] [aW : Abelian 𝒲]
    [lX : Linear ℚ 𝒳] [lY : Linear ℚ 𝒴] [lW : Linear ℚ 𝒲]
    (eX : LinearAbelian.of 𝒳 = .of (RationalSheaf X))
    (eY : LinearAbelian.of 𝒴 = .of (RationalSheaf Y))
    (eW : LinearAbelian.of 𝒲 = .of (RationalSheaf W))
    {A₁ : 𝒳} {A₂ : 𝒴} {A : 𝒲} (hA₁ : HEq A₁ (rationalConstantSheaf X))
    (hA₂ : HEq A₂ (rationalConstantSheaf Y)) (hA : HEq A (rationalConstantSheaf W))
    {P₁ : 𝒳 ⥤ 𝒲} {P₂ : 𝒴 ⥤ 𝒲} (hP₁ : HEq P₁ (pb p₁)) (hP₂ : HEq P₂ (pb p₂))
    [P₁.Additive] [PreservesFiniteLimits P₁] [PreservesFiniteColimits P₁]
    [P₂.Additive] [PreservesFiniteLimits P₂] [PreservesFiniteColimits P₂]
    {u₁ : P₁.obj A₁ ≅ A} {u₂ : P₂.obj A₂ ≅ A} (hu₁ : HEq u₁ (unitPb p₁)) (hu₂ : HEq u₂ (unitPb p₂))
    {G₁ : DerivedCategory 𝒳 ⥤ DerivedCategory 𝒲} {G₂ : DerivedCategory 𝒴 ⥤ DerivedCategory 𝒲}
    (hG₁ : G₁ = P₁.mapDerivedCategory) (hG₂ : G₂ = P₂.mapDerivedCategory)
    [c₁ : G₁.CommShift ℤ] [c₂ : G₂.CommShift ℤ]
    (hc₁ : HEq c₁ (inferInstance : P₁.mapDerivedCategory.CommShift ℤ))
    (hc₂ : HEq c₂ (inferInstance : P₂.mapDerivedCategory.CommShift ℤ))
    {v₁ : G₁.obj ((DerivedCategory.singleFunctor 𝒳 0).obj A₁) ≅
      (DerivedCategory.singleFunctor 𝒲 0).obj A}
    {v₂ : G₂.obj ((DerivedCategory.singleFunctor 𝒴 0).obj A₂) ≅
      (DerivedCategory.singleFunctor 𝒲 0).obj A}
    (hv₁ : HEq v₁ (unitIso P₁ u₁)) (hv₂ : HEq v₂ (unitIso P₂ u₂))
    (Φ : (∀ i : Fin (d + 1),
      ((DerivedCategory.singleFunctor 𝒳 0).obj A₁ ⟶
        ((DerivedCategory.singleFunctor 𝒳 0).obj A₁)⟦((i : ℕ) : ℤ)⟧) ⊗[ℚ]
      ((DerivedCategory.singleFunctor 𝒴 0).obj A₂ ⟶
        ((DerivedCategory.singleFunctor 𝒴 0).obj A₂)⟦n - ((i : ℕ) : ℤ)⟧)) →ₗ[ℚ]
      ((DerivedCategory.singleFunctor 𝒲 0).obj A ⟶ ((DerivedCategory.singleFunctor 𝒲 0).obj A)⟦n⟧))
    (hΦ : ∀ (i : Fin (d + 1)) (a) (b), Φ (Pi.single i (a ⊗ₜ b)) =
      ShiftedHom.comp (pullCls G₁ v₁ _ a) (pullCls G₂ v₂ _ b) (sub_add_cancel n _)) :
    Function.Bijective Φ := by
  cases eX
  cases eY
  cases eW
  obtain rfl := eq_of_heq hA₁
  obtain rfl := eq_of_heq hA₂
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hP₁
  obtain rfl := eq_of_heq hP₂
  obtain rfl := eq_of_heq hu₁
  obtain rfl := eq_of_heq hu₂
  subst hG₁ hG₂
  obtain rfl := eq_of_heq hc₁
  obtain rfl := eq_of_heq hc₂
  obtain rfl := eq_of_heq hv₁
  obtain rfl := eq_of_heq hv₂
  have hΦ' : Φ = cupMap ℚ (pb p₁).mapDerivedCategory (pb p₂).mapDerivedCategory
      (unitIso (pb p₁) (unitPb p₁)) (unitIso (pb p₂) (unitPb p₂)) d n :=
    LinearMap.pi_ext' fun i => TensorProduct.ext' fun a b =>
      (hΦ i a b).trans (cupMap_single ℚ _ _ _ _ d n i a b).symm
  rw [hΦ']
  exact h.bijective_cupMap hd n

end MathlibExt.AlgebraicGeometry.BettiKunneth
