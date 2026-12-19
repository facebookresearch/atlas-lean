/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalUnits
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Additive original coefficients in the actual relative derived map

When the target coefficient category is preadditive, the relative original-unit
map is additive in its original coefficient $\mu:H\circ T\to T'\circ\Gamma$.
The actual source unit is fixed, and its native right-derived universal property
determines the map from the relative unit. Zero, sums, negatives and natural
scalar multiples therefore retain their original coefficient meaning.

The reader $H$ is not required to be additive: addition occurs entirely in the
target category, and only ordinary composition with the fixed mapped source unit
is used. Structural derivability earns the postreader universal property.
No exactness, flatness, or comparison invertibility premise is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A : MorphismProperty A}
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  {T : C ⥤ E} {T' : C' ⥤ E'} (H : E ⥤ E') {RF : D ⥤ E} {RF' : D' ⥤ E'}
  (α : T ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]
  (α' : T' ⟶ L' ⋙ RF') [RF'.IsRightDerivedFunctor α' W']
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)

/-- **The zero original coefficient gives the actual zero relative map.**
The target original unit and inverse localization square follow a zero morphism,
so the relative unit is zero. Native uniqueness then proves the derived map is zero.

Source: derived here. -/
theorem relativeRightDerivedMap_zero :
    relativeRightDerivedMap Γ L L' B ω H α' (0 : T ⋙ H ⟶ Γ.functor ⋙ T') Φ h α = 0 := by
  letI : (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W :=
    isRightDerivedFunctor_original_postreader
      (L := L) (H := H) (Φ := Φ) (h := h) (α := α)
  apply (RF ⋙ H).rightDerived_ext
    (whiskerRight α H ≫ (Functor.associator L RF H).hom) W (B ⋙ RF')
  ext X
  have hs := relativeRightDerivedMap_original_unit Γ L L' B ω H α'
    (0 : T ⋙ H ⟶ Γ.functor ⋙ T') Φ h α X
  simpa only [NatTrans.comp_app, NatTrans.app_zero, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id, Limits.zero_comp, Limits.comp_zero] using hs

/-- **The sum of two original coefficients gives the sum of their actual relative maps.**
For $\mu,\nu:H\circ T\to T'\circ\Gamma$, one has
$\delta_{\mu+\nu}=\delta_\mu+\delta_\nu$.
Preadditive composition and the two original-unit equations prove the law;
additivity of $H$ is not required.

Source: derived here. -/
theorem relativeRightDerivedMap_add (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H α' (μ + ν) Φ h α =
      relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α +
        relativeRightDerivedMap Γ L L' B ω H α' ν Φ h α := by
  letI : (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W :=
    isRightDerivedFunctor_original_postreader
      (L := L) (H := H) (Φ := Φ) (h := h) (α := α)
  apply (RF ⋙ H).rightDerived_ext
    (whiskerRight α H ≫ (Functor.associator L RF H).hom) W (B ⋙ RF')
  ext X
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id]
  have hμ := relativeRightDerivedMap_original_unit Γ L L' B ω H α' μ Φ h α X
  have hν := relativeRightDerivedMap_original_unit Γ L L' B ω H α' ν Φ h α X
  have hsum := relativeRightDerivedMap_original_unit Γ L L' B ω H α' (μ + ν) Φ h α X
  calc
    _ = (μ + ν).app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X) := hsum
    _ = (μ.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X)) +
        (ν.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X)) := by
      simp only [NatTrans.app_add, Preadditive.add_comp]
    _ = _ := by rw [NatTrans.app_add, Preadditive.comp_add, hμ, hν]

/-- **Negating the original coefficient negates the actual relative map.**
The zero and sum laws determine the additive inverse without any desired-map premise.

Source: derived here. -/
theorem relativeRightDerivedMap_neg (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H α' (-μ) Φ h α =
      -relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α := by
  apply add_left_cancel (a := relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α)
  rw [← relativeRightDerivedMap_add Γ L L' B ω H α α' Φ h μ (-μ),
    add_neg_cancel, relativeRightDerivedMap_zero, add_neg_cancel]

/-- **Natural scalar multiples retain the original relative coefficient action.**
For every $n\in\mathbb N$, $\delta_{n\mu}=n\delta_\mu$.
The proof uses the actual zero and sum laws, not scalar regularity or invertibility.

Source: derived here. -/
theorem relativeRightDerivedMap_nsmul (n : ℕ) (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H α' (n • μ) Φ h α =
      n • relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α := by
  induction n with
  | zero => simp only [zero_nsmul, relativeRightDerivedMap_zero]
  | succ n ih =>
      rw [succ_nsmul, relativeRightDerivedMap_add, ih, succ_nsmul]

end CategoryTheory.Functor
