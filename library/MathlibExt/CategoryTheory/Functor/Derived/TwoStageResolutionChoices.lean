/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.TwoStageResolutionTransport
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoicePostcomposition
public import MathlibExt.CategoryTheory.Localization.DerivabilityPostcomposition

/-!
# Original replacement-choice isomorphisms in the two-stage target model

For two pairs $(u,v),(u',v')$ over the same original source object, the
earned forward two-stage comparisons determine the target-model isomorphism
$\gamma=d_{u',v'}^{-1}d_{u,v}$. The existing public single-functor choice
isomorphism $\chi_{13}$ satisfies $m_{v'}\chi_{13}=\gamma m_v$.

The two-stage choice has identity and cocycle laws because it is the identity
source transport in the derived composite. Arbitrary target readers respect
the square; the published postcomposition API identifies the observed source
choice with the canonical choice for the postcomposed coefficient functor.

These are paired target-model choices. No new raw replacement-choice
natural isomorphism, adjunction or existence of injective replacements is asserted.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

private theorem existing_choice_hom_transport_id {A C D E : Type*}
    [Category* A] [Category* C] [Category* D] [Category* E]
    {W_A : MorphismProperty A} {W : MorphismProperty C}
    (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ E) (L : C ⥤ D) [L.IsLocalization W] (h : Φ.Derives T)
    (I I' : A) {K : C} (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W u') :
    (totalRightDerivedResolutionChoiceIso Φ T L h I I' u hu u' hu').hom =
      totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' (𝟙 K) := by
  letI : T.HasPointwiseRightDerivedFunctor W := h.hasPointwiseRightDerivedFunctor
  letI : T.HasRightDerivedFunctor W := T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W
  let c := totalRightDerivedResolutionComparison T L W u hu
  let c' := totalRightDerivedResolutionComparison T L W u' hu'
  letI : IsIso c' :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h I' u' hu'
  change c ≫ inv c' = (c ≫ (T.totalRightDerived L W).map (L.map (𝟙 K))) ≫ inv c'
  rw [L.map_id, Functor.map_id, Category.comp_id]

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uA vA uB vB uE vE

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {E : Type uE} [Category.{vE} E]
  {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃}
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  [(F₁₂ ⋙ L₂).HasRightDerivedFunctor W₁]
  [(F₂₃ ⋙ L₃).HasRightDerivedFunctor W₂]
  {W_A : MorphismProperty A} {W_B : MorphismProperty B}
  (Φ : LocalizerMorphism W_A W₁) [Φ.IsRightDerivabilityStructure]
  (Ψ : LocalizerMorphism W_B W₂) [Ψ.IsRightDerivabilityStructure]
  (h₁₂ : Φ.Derives (F₁₂ ⋙ L₂)) (h₂₃ : Ψ.Derives (F₂₃ ⋙ L₃))

/-- **Two original replacement pairs give the earned target-model choice isomorphism.**
For $(u,v)$ and $(u',v')$ over $K$, the map between the actual outer models is
$\gamma=d_{u',v'}^{-1}\circ d_{u,v}$. Structural derivability earns the two
forward comparison isomorphisms. The replacement objects and maps are retained.

Source: derived here. -/
def totalRightDerivedTwoStageResolutionChoiceIso
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    L₃.obj (F₂₃.obj (Ψ.functor.obj J)) ≅ L₃.obj (F₂₃.obj (Ψ.functor.obj J')) := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I J u hu v hv
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I' J' u' hu' v' hv'
  exact asIso d ≪≫ (asIso d').symm

/-- **The paired target choice is the identity source transport.**
The hom of $\gamma$ is exactly $\mathcal T_2(1_K)$ between the specified pairs.
This links the earned isomorphism to the existing two-stage morphism construction.

Source: derived here. -/
theorem totalRightDerivedTwoStageResolutionChoiceIso_hom_eq_transport_id
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    (totalRightDerivedTwoStageResolutionChoiceIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
      I I' J J' u hu u' hu' v hv v' hv').hom =
    totalRightDerivedTwoStageResolutionTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
      I I' J J' u hu u' hu' v hv v' hv' (𝟙 K) := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I J u hu v hv
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I' J' u' hu' v' hv'
  change d ≫ inv d' = d ≫ (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
    ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)).map (L₁.map (𝟙 K)) ≫ inv d'
  rw [L₁.map_id, Functor.map_id, Category.id_comp]

/-- **The actual paired target choice has the identity law.**
Using the same original pair at both ends gives $\gamma=\operatorname{refl}$ on its outer model.
The identity source transport proves the law.

Source: derived here. -/
theorem totalRightDerivedTwoStageResolutionChoiceIso_self
    (I : A) (J : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v) :
    totalRightDerivedTwoStageResolutionChoiceIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
      I I J J u hu u hu v hv v hv = Iso.refl _ := by
  apply Iso.ext
  exact (totalRightDerivedTwoStageResolutionChoiceIso_hom_eq_transport_id
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I I J J u hu u hu v hv v hv).trans
    (totalRightDerivedTwoStageResolutionTransport_id L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I J u hu v hv)

/-- **The actual paired target choices satisfy the cocycle law.**
For three original pairs over $K$, $\gamma_{23}\circ\gamma_{12}=\gamma_{13}$.
The two-stage composition law proves coherence without selecting new comparison maps.

Source: derived here. -/
theorem totalRightDerivedTwoStageResolutionChoiceIso_cocycle
    (I I' I'' : A) (J J' J'' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (u'' : K ⟶ Φ.functor.obj I'') (hu'' : W₁ u'')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v')
    (v'' : F₁₂.obj (Φ.functor.obj I'') ⟶ Ψ.functor.obj J'') (hv'' : W₂ v'') :
    totalRightDerivedTwoStageResolutionChoiceIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
        I I' J J' u hu u' hu' v hv v' hv' ≪≫
      totalRightDerivedTwoStageResolutionChoiceIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
        I' I'' J' J'' u' hu' u'' hu'' v' hv' v'' hv'' =
      totalRightDerivedTwoStageResolutionChoiceIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
        I I'' J J'' u hu u'' hu'' v hv v'' hv'' := by
  apply Iso.ext
  simp only [Iso.trans_hom, totalRightDerivedTwoStageResolutionChoiceIso_hom_eq_transport_id]
  simpa only [Category.id_comp] using totalRightDerivedTwoStageResolutionTransport_comp
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I I' I'' J J' J''
    u hu u' hu' u'' hu'' v hv v' hv' v'' hv'' (𝟙 K) (𝟙 K)

variable {F₁₃ : C₁ ⥤ C₃} [(F₁₃ ⋙ L₃).HasRightDerivedFunctor W₁]
  (h₁₃ : Φ.Derives (F₁₃ ⋙ L₃)) (e : F₁₂ ⋙ F₂₃ ≅ F₁₃)

/-- **The existing source choice and paired target choice respect the original model comparison.**
Let $\chi_{13}$ be the published direct resolution-choice isomorphism and
$\gamma$ the paired target choice above. Then $m_{v'}\circ\chi_{13}=\gamma\circ m_v$.
The actual native comparison supplies the square; no replacement lift is assumed.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_choice_naturality
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    (totalRightDerivedResolutionChoiceIso Φ (F₁₃ ⋙ L₃) L₁ h₁₃ I I' u hu u' hu').hom ≫
        totalRightDerivedCompositionModelMap L₃ e v' =
      totalRightDerivedCompositionModelMap L₃ e v ≫
        (totalRightDerivedTwoStageResolutionChoiceIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
          I I' J J' u hu u' hu' v hv v' hv').hom := by
  rw [existing_choice_hom_transport_id,
    totalRightDerivedTwoStageResolutionChoiceIso_hom_eq_transport_id]
  exact totalRightDerivedCompositionModelMap_transport_naturality
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ h₁₃ e I I' J J' u hu u' hu' v hv v' hv' (𝟙 K)

/-- **The canonical postcomposed source choice respects the observed two-stage model map.**
For any reader $H:D_3\to E$, let $\chi^H_{13}$ be the published canonical
resolution choice for $HT_{13}$ using the actual postcomposed derivability witness.
The equation is $H(m_{v'})\circ\chi^H_{13}=H(\gamma)\circ H(m_v)$.
The existing postcomposition theorem identifies the source choice, so this
does not assume a comparison between arbitrary right derived functors under $H$.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_choice_postcomposition
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v')
    (H : D₃ ⥤ E) :
    (totalRightDerivedResolutionChoiceIso Φ ((F₁₃ ⋙ L₃) ⋙ H) L₁
      (h₁₃.postcompose H) I I' u hu u' hu').hom ≫
        H.map (totalRightDerivedCompositionModelMap L₃ e v') =
      H.map (totalRightDerivedCompositionModelMap L₃ e v) ≫
        (H.mapIso (totalRightDerivedTwoStageResolutionChoiceIso
          L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I I' J J' u hu u' hu' v hv v' hv')).hom := by
  have hc := totalRightDerivedResolutionChoiceIso_map_postcomposition
    Φ (F₁₃ ⋙ L₃) L₁ h₁₃ H I I' u hu u' hu'
  change H.map (totalRightDerivedResolutionChoiceIso
      Φ (F₁₃ ⋙ L₃) L₁ h₁₃ I I' u hu u' hu').hom =
    (totalRightDerivedResolutionChoiceIso Φ ((F₁₃ ⋙ L₃) ⋙ H) L₁
      (h₁₃.postcompose H) I I' u hu u' hu').hom at hc
  calc
    _ = H.map (totalRightDerivedResolutionChoiceIso
        Φ (F₁₃ ⋙ L₃) L₁ h₁₃ I I' u hu u' hu').hom ≫
          H.map (totalRightDerivedCompositionModelMap L₃ e v') :=
      congrArg (fun f => f ≫ H.map (totalRightDerivedCompositionModelMap L₃ e v')) hc.symm
    _ = H.map ((totalRightDerivedResolutionChoiceIso
        Φ (F₁₃ ⋙ L₃) L₁ h₁₃ I I' u hu u' hu').hom ≫
          totalRightDerivedCompositionModelMap L₃ e v') := (H.map_comp _ _).symm
    _ = H.map (totalRightDerivedCompositionModelMap L₃ e v ≫
        (totalRightDerivedTwoStageResolutionChoiceIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
          I I' J J' u hu u' hu' v hv v' hv').hom) :=
      congrArg H.map (totalRightDerivedCompositionModelMap_choice_naturality
        L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ h₁₃ e I I' J J' u hu u' hu' v hv v' hv')
    _ = _ := H.map_comp _ _

end CategoryTheory.Functor
