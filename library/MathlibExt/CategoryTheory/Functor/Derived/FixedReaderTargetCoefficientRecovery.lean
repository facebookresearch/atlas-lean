/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderNativeResolutionDetection
public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalCoefficients

/-!
# Actual target coefficient transformations in fixed-reader recovery

For $\theta:T'\to T''$, compose the relative derived coefficient with the
native derived target transformation. Its complete native-resolution equality
test is the original model value followed by $\theta_{\Phi'J}$.
The original coefficient transformation and target replacement map retain
their actual order.

When the original target components are monic on the adapted image, these
post-transformation tests reflect the untransformed relative-map equality.
The monomorphisms are explicit original coefficient hypotheses, not assumed
derived-map reflection or a faithful tensor-reader premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' T'' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] [T''.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h' : Φ'.Derives T') (h'' : Φ'.Derives T'')
  (θ : T' ⟶ T'')

include h'' in
/-- **The native target derived coefficient has the original transformed-model equality test.**
Composing $\delta_\mu,\delta_\nu$ with $B(R\theta)$ gives equal maps iff
their original native-resolution values followed by $\theta_{\Phi'R.X_1}$
agree. Original coefficient naturality and the target-refinement map prove this
criterion without a desired derived-reflection hypothesis.

Source: derived here. -/
theorem fixedReaderTargetCoefficient_eq_iff_nativeResolutionValues
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) ≫
        whiskerLeft B (rightDerivedNatTrans (T'.totalRightDerived L' W')
          (T''.totalRightDerived L' W') (T'.totalRightDerivedUnit L' W')
          (T''.totalRightDerivedUnit L' W') W' θ) =
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
        Φ h (T.totalRightDerivedUnit L W) ≫
        whiskerLeft B (rightDerivedNatTrans (T'.totalRightDerived L' W')
          (T''.totalRightDerived L' W') (T'.totalRightDerivedUnit L' W')
          (T''.totalRightDerivedUnit L' W') W' θ) ↔
      ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
        (μ.app (Φ.functor.obj I) ≫ T'.map R.w) ≫ θ.app (Φ'.functor.obj R.X₁) =
          (ν.app (Φ.functor.obj I) ≫ T'.map R.w) ≫ θ.app (Φ'.functor.obj R.X₁) := by
  rw [relativeRightDerivedMap_coefficient_naturality Γ L L' B ω H
      (T.totalRightDerivedUnit L W) (T'.totalRightDerivedUnit L' W')
      (T''.totalRightDerivedUnit L' W') Φ h μ θ,
    relativeRightDerivedMap_coefficient_naturality Γ L L' B ω H
      (T.totalRightDerivedUnit L W) (T'.totalRightDerivedUnit L' W')
      (T''.totalRightDerivedUnit L' W') Φ h ν θ]
  have heq := fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
    Γ L L' B ω T T'' H Φ h Φ' h''
    (μ ≫ whiskerLeft Γ.functor θ) (ν ≫ whiskerLeft Γ.functor θ)
  refine heq.trans ?_
  constructor
  · intro hv I R
    have hm := hv I R
    simpa only [NatTrans.comp_app, whiskerLeft_app, Category.assoc,
      ← θ.naturality R.w] using hm
  · intro hv I R
    have hm := hv I R
    simpa only [NatTrans.comp_app, whiskerLeft_app, Category.assoc,
      θ.naturality R.w] using hm

include h' h'' in
/-- **Original adapted monomorphisms reflect the fixed-reader derived coefficient equality.**
If every $\theta_{\Phi'J}$ is monic, the actual target-derived-transformed
relative maps agree exactly when the original relative maps agree. Cancellation
occurs on the original model coefficients, not on an assumed monic derived map.

Source: derived here. -/
theorem fixedReaderTargetCoefficient_reflects_eq_of_adapted_mono
    (hmono : ∀ J : A', Mono (θ.app (Φ'.functor.obj J)))
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) ≫
        whiskerLeft B (rightDerivedNatTrans (T'.totalRightDerived L' W')
          (T''.totalRightDerived L' W') (T'.totalRightDerivedUnit L' W')
          (T''.totalRightDerivedUnit L' W') W' θ) =
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
        Φ h (T.totalRightDerivedUnit L W) ≫
        whiskerLeft B (rightDerivedNatTrans (T'.totalRightDerived L' W')
          (T''.totalRightDerived L' W') (T'.totalRightDerivedUnit L' W')
          (T''.totalRightDerivedUnit L' W') W' θ) ↔
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) =
        relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
          Φ h (T.totalRightDerivedUnit L W) := by
  rw [fixedReaderTargetCoefficient_eq_iff_nativeResolutionValues
    Γ L L' B ω T T' T'' H Φ h Φ' h'' θ μ ν,
    fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
      Γ L L' B ω T T' H Φ h Φ' h' μ ν]
  constructor
  · intro hv I R
    letI : Mono (θ.app (Φ'.functor.obj R.X₁)) := hmono R.X₁
    exact (cancel_mono (θ.app (Φ'.functor.obj R.X₁))).1 (hv I R)
  · intro hv I R
    exact congrArg (fun m => m ≫ θ.app (Φ'.functor.obj R.X₁)) (hv I R)

end CategoryTheory.Functor
