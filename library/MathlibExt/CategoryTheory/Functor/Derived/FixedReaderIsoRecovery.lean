/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderNativeResolutionDetection
public import MathlibExt.CategoryTheory.Functor.Derived.RelativeReaderTransport

/-!
# Coherent fixed-reader recovery through an original reader isomorphism

For a specified natural isomorphism $\sigma:H\cong H'$, transport original
coefficients by $\sigma^{-1}T$. Their actual relative derived maps transport
by $\sigma^{-1}RF$. Equality of the transported maps therefore detects exactly
the original fixed-reader equality.

The native-resolution values keep the original target replacement map and the
same reader isomorphism at the original adapted coefficient object. No tensor
faithfulness or desired comparison isomorphism is assumed.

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
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] {H H' : E ⥤ E'} (σ : H ≅ H')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')

/-- **Transporting the original fixed reader preserves exactly the relative derived equality.**
The two transported coefficients are $\mu\circ\sigma^{-1}T$ and
$\nu\circ\sigma^{-1}T$. The actual native derived transport equation
identifies their maps with the original maps after the specified reader isomorphism.
Cancelling that actual isomorphism proves the equality criterion.

Source: derived here. -/
theorem fixedReaderIso_reflects_relativeDerived_eq
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H' (T'.totalRightDerivedUnit L' W')
        (whiskerLeft T σ.inv ≫ μ) Φ h (T.totalRightDerivedUnit L W) =
      relativeRightDerivedMap Γ L L' B ω H' (T'.totalRightDerivedUnit L' W')
        (whiskerLeft T σ.inv ≫ ν) Φ h (T.totalRightDerivedUnit L W) ↔
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) =
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
        Φ h (T.totalRightDerivedUnit L W) := by
  rw [relativeRightDerivedMap_readerIso_transport Γ L L' B ω
      (T.totalRightDerivedUnit L W) (T'.totalRightDerivedUnit L' W') Φ h σ μ,
    relativeRightDerivedMap_readerIso_transport Γ L L' B ω
      (T.totalRightDerivedUnit L W) (T'.totalRightDerivedUnit L' W') Φ h σ ν]
  exact cancel_epi (whiskerLeft (T.totalRightDerived L W) σ.inv)

include h' in
/-- **The reader-isomorphism equality test retains the actual original resolution values.**
Equality after transporting the fixed reader is equivalent to equality of
$T'(R.w)\circ\mu_{\Phi I}$ and $T'(R.w)\circ\nu_{\Phi I}$ on every native
target right resolution. The original source and target models earn this test;
no pre-reader coefficient faithfulness is assumed.

Source: derived here. -/
theorem fixedReaderIso_eq_iff_originalResolutionValues
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    relativeRightDerivedMap Γ L L' B ω H' (T'.totalRightDerivedUnit L' W')
        (whiskerLeft T σ.inv ≫ μ) Φ h (T.totalRightDerivedUnit L W) =
      relativeRightDerivedMap Γ L L' B ω H' (T'.totalRightDerivedUnit L' W')
        (whiskerLeft T σ.inv ≫ ν) Φ h (T.totalRightDerivedUnit L W) ↔
      ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
        μ.app (Φ.functor.obj I) ≫ T'.map R.w =
          ν.app (Φ.functor.obj I) ≫ T'.map R.w := by
  exact (fixedReaderIso_reflects_relativeDerived_eq Γ L L' B ω T T' σ Φ h μ ν).trans
    (fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
      Γ L L' B ω T T' H Φ h Φ' h' μ ν)

end CategoryTheory.Functor
