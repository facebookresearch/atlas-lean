/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeCanonicalRefinement

/-!
# Original coefficients through independent relative replacement models

For an original coefficient $\mu:H\circ T\to T'\circ\Gamma$, the actual
model coefficient is $T'(v)\circ\mu_I$. Source and target native resolution
transports on $u$ and on the combined map $v\circ\Gamma(u)$ commute with this
coefficient. The relative derived map's original model equation proves the rectangle.

The target model isomorphism is earned from structural target derivability.
Independent source and target choices use the published native choice isomorphisms,
and actual localized cochain-map lifts retain their original reader values.
No duplicate model-choice construction or desired-map naturality is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

private lemma native_resolution_transport_reader
    {A C D E : Type*} [Category* A] [Category* C] [Category* D] [Category* E]
    {W_A : MorphismProperty A} {W : MorphismProperty C}
    (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ E) [T.HasRightDerivedFunctor W] (L : C ⥤ D) [L.IsLocalization W]
    (h : Φ.Derives T) (I I' : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W u') (f : K ⟶ K') :
    totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' f ≫
        totalRightDerivedResolutionComparison T L W u' hu' =
      totalRightDerivedResolutionComparison T L W u hu ≫
        (T.totalRightDerived L W).map (L.map f) := by
  let c := totalRightDerivedResolutionComparison T L W u hu
  let c' := totalRightDerivedResolutionComparison T L W u' hu'
  let R := T.totalRightDerived L W
  letI : IsIso c' :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h I' u' hu'
  change ((c ≫ R.map (L.map f)) ≫ inv c') ≫ c' = c ≫ R.map (L.map f)
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private lemma native_resolution_transport_id_choice
    {A C D E : Type*} [Category* A] [Category* C] [Category* D] [Category* E]
    {W_A : MorphismProperty A} {W : MorphismProperty C}
    (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ E) (L : C ⥤ D) [L.IsLocalization W]
    (h : Φ.Derives T) (I I' : A) {K : C}
    (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W u') :
    totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' (𝟙 K) =
      (totalRightDerivedResolutionChoiceIso Φ T L h I I' u hu u' hu').hom := by
  simp only [totalRightDerivedResolutionTransport, totalRightDerivedResolutionChoiceIso,
    Functor.map_id, Category.comp_id, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

/-- **Native source and combined-target transports commute with the original model coefficient.**
For $f:K\to K'$, let $x$ be the published source transport and $y$ the
published target transport on $v\circ\Gamma(u)$ and $v'\circ\Gamma(u')$.
Then $(T'(v')\circ\mu_{I'})\circ H(x)=y\circ(T'(v)\circ\mu_I)$.
The actual relative derived model reader and native naturality prove the rectangle.

Source: derived here. -/
theorem relativeOriginalModelCoefficient_nativeTransport
    {K K' : C} (I I' : A) (J J' : A')
    (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W u')
    (v : Γ.functor.obj (Φ.functor.obj I) ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj (Φ.functor.obj I') ⟶ Φ'.functor.obj J') (hv' : W' v')
    (f : K ⟶ K') :
    H.map (totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' f) ≫
        (μ.app (Φ.functor.obj I') ≫ T'.map v') =
      (μ.app (Φ.functor.obj I) ≫ T'.map v) ≫
        totalRightDerivedResolutionTransport Φ' T' L' h' J J'
          (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
          (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f) := by
  let x := totalRightDerivedResolutionTransport Φ T L h I I' u hu u' hu' f
  let y := totalRightDerivedResolutionTransport Φ' T' L' h' J J'
    (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
    (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f)
  let c := totalRightDerivedResolutionComparison T L W u hu
  let c' := totalRightDerivedResolutionComparison T L W u' hu'
  let d := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') u hu v hv
  let d' := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') u' hu' v' hv'
  let m := μ.app (Φ.functor.obj I) ≫ T'.map v
  let m' := μ.app (Φ.functor.obj I') ≫ T'.map v'
  let δ := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
    Φ h (T.totalRightDerivedUnit L W)
  let R := T.totalRightDerived L W
  let R' := T'.totalRightDerived L' W'
  letI : IsIso d' := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') (Φ' := Φ') (h' := h') J' u' hu' v' hv'
  have hx : x ≫ c' = c ≫ R.map (L.map f) :=
    native_resolution_transport_reader Φ T L h I I' u hu u' hu' f
  have hm : H.map c ≫ δ.app (L.obj K) = m ≫ d :=
    relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu v hv
  have hm' : H.map c' ≫ δ.app (L.obj K') = m' ≫ d' :=
    relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u' hu' v' hv'
  have hy : y ≫ d' = d ≫ R'.map (B.map (L.map f)) :=
    relativeTarget_nativeTransport_reader Γ L L' B ω T' Φ' h'
      J J' u hu u' hu' v hv v' hv' f
  change H.map x ≫ m' = m ≫ y
  apply (cancel_mono d').1
  calc
    _ = H.map x ≫ (H.map c' ≫ δ.app (L.obj K')) := by
      simpa only [Category.assoc] using congrArg (fun z => H.map x ≫ z) hm'.symm
    _ = H.map c ≫ (H.map (R.map (L.map f)) ≫ δ.app (L.obj K')) := by
      simpa only [H.map_comp, Category.assoc] using congrArg
        (fun z => H.map z ≫ δ.app (L.obj K')) hx
    _ = H.map c ≫ (δ.app (L.obj K) ≫ R'.map (B.map (L.map f))) :=
      congrArg (fun z => H.map c ≫ z) (δ.naturality (L.map f))
    _ = (m ≫ d) ≫ R'.map (B.map (L.map f)) := by
      simpa only [Category.assoc] using congrArg
        (fun z => z ≫ R'.map (B.map (L.map f))) hm
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun z => m ≫ z) hy.symm

/-- **Independent native source and target choices preserve the actual model coefficient.**
For two pairs over the same $K$, use the published source choice isomorphism
and target choice isomorphism for the combined weak replacements.
They satisfy $(T'(v')\circ\mu_{I'})\circ H(\chi)=\psi\circ(T'(v)\circ\mu_I)$.
Only the existing choice isomorphisms and the earned relative model equation are used.

Source: derived here. -/
theorem relativeOriginalModelCoefficient_independentChoices
    {K : C} (I I' : A) (J J' : A')
    (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W u')
    (v : Γ.functor.obj (Φ.functor.obj I) ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj (Φ.functor.obj I') ⟶ Φ'.functor.obj J') (hv' : W' v') :
    H.map (totalRightDerivedResolutionChoiceIso Φ T L h I I' u hu u' hu').hom ≫
        (μ.app (Φ.functor.obj I') ≫ T'.map v') =
      (μ.app (Φ.functor.obj I) ≫ T'.map v) ≫
        (totalRightDerivedResolutionChoiceIso Φ' T' L' h' J J'
          (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
          (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv')).hom := by
  simpa only [Functor.map_id, native_resolution_transport_id_choice] using
    (relativeOriginalModelCoefficient_nativeTransport Γ L L' B ω T T' H Φ h Φ' h' μ
      I I' J J' u hu u' hu' v hv v' hv' (𝟙 K))

/-- **Actual localized source and target refinements retain the original coefficient rectangle.**
If $g$ and $q$ satisfy the two original localized replacement squares, then
$(T'(v')\circ\mu_{I'})\circ H(Tg)=T'(q)\circ(T'(v)\circ\mu_I)$.
The published localized-square transport theorems identify the actual cochain
maps; no unlocalized-square or desired-naturality premise is added.

Source: derived here. -/
theorem relativeOriginalModelCoefficient_actualLocalizedRefinements
    {K K' : C} (I I' : A) (J J' : A')
    (u : K ⟶ Φ.functor.obj I) (hu : W u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W u')
    (v : Γ.functor.obj (Φ.functor.obj I) ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj (Φ.functor.obj I') ⟶ Φ'.functor.obj J') (hv' : W' v')
    (f : K ⟶ K') (g : Φ.functor.obj I ⟶ Φ.functor.obj I')
    (q : Φ'.functor.obj J ⟶ Φ'.functor.obj J')
    (hg : L.map u ≫ L.map g = L.map f ≫ L.map u')
    (hq : L'.map (Γ.functor.map u ≫ v) ≫ L'.map q =
      L'.map (Γ.functor.map f) ≫ L'.map (Γ.functor.map u' ≫ v')) :
    H.map (T.map g) ≫ (μ.app (Φ.functor.obj I') ≫ T'.map v') =
      (μ.app (Φ.functor.obj I) ≫ T'.map v) ≫ T'.map q := by
  have hs := totalRightDerivedResolutionTransport_eq_map_of_localized_square
    Φ T L h I I' u hu u' hu' f g hg
  have ht := totalRightDerivedResolutionTransport_eq_map_of_localized_square Φ' T' L' h'
    J J' (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv)
    (Γ.functor.map u' ≫ v') (W'.comp_mem _ _ (Γ.map u' hu') hv') (Γ.functor.map f) q hq
  rw [← hs, ← ht]
  exact relativeOriginalModelCoefficient_nativeTransport Γ L L' B ω T T' H Φ h Φ' h' μ
    I I' J J' u hu u' hu' v hv v' hv' f

end CategoryTheory.Functor
