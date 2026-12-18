/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderGlobalModelCriterion

/-!
# Equality recovery after an arbitrary further reader

For a further reader $P:E'\to Z$, the postread relative derived coefficients
agree exactly when the postread original native-resolution coefficient values
agree. The original source/target model isomorphisms remain isomorphisms after
$P$, and the source adapted image remains essentially surjective after localization.

The criterion compares the images under $P$. It does not assume or conclude
that $P$ reflects raw original coefficients, maps or exactness. This is the
recovery boundary used by nonfaithful and nonflat coefficient readers.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {Z : Type uZ} [Category.{vZ} Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')

include h' in
/-- **Postread native model values detect postread relative derived coefficient equality.**
For $P:E'\to Z$, the natural maps $P\delta_\mu,P\delta_\nu$ agree iff
$P(T'(R.w)\circ\mu_{\Phi I})=P(T'(R.w)\circ\nu_{\Phi I})$ on every
native target right resolution. The criterion is after the reader; faithfulness
or exactness of $P$ is not assumed.

Source: derived here. -/
theorem fixedReaderFurtherReader_eq_iff_nativeResolutionValues
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') (P : E' ⥤ Z) :
    whiskerRight (relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W)) P =
      whiskerRight (relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
        Φ h (T.totalRightDerivedUnit L W)) P ↔
      ∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
        P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) =
          P.map (ν.app (Φ.functor.obj I) ≫ T'.map R.w) := by
  let δμ := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
    Φ h (T.totalRightDerivedUnit L W)
  let δν := relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
    Φ h (T.totalRightDerivedUnit L W)
  constructor
  · intro heq I R
    let u := 𝟙 (Φ.functor.obj I)
    let hu : W u := W.id_mem _
    let d := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u hu R.w R.hw
    letI : IsIso d := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') (Φ' := Φ') (h' := h') R.X₁ u hu R.w R.hw
    have hm := congrArg P.map
      (relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu R.w R.hw)
    have hn := congrArg P.map
      (relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h ν u hu R.w R.hw)
    simp only [P.map_comp] at hm hn
    have hc := congrArg (fun a => a.app (L.obj (Φ.functor.obj I))) heq
    simp only [whiskerRight_app] at hc
    apply (cancel_mono (P.map d)).1
    simpa only [P.map_comp] using hm.symm.trans (by rw [hc]; exact hn)
  · intro hmvalues
    letI : (Φ.functor ⋙ L).EssSurj := Φ.essSurj_of_hasRightResolutions L
    apply NatTrans.ext
    intro X
    let I := (Φ.functor ⋙ L).objPreimage X
    let e := (Φ.functor ⋙ L).objObjPreimageIso X
    have hi : P.map (δμ.app (L.obj (Φ.functor.obj I))) =
        P.map (δν.app (L.obj (Φ.functor.obj I))) := by
      let R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I)) := Classical.arbitrary _
      let u := 𝟙 (Φ.functor.obj I)
      let hu : W u := W.id_mem _
      let c := totalRightDerivedResolutionComparison T L W u hu
      letI : IsIso c :=
        isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h I u hu
      have hm := congrArg P.map
        (relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu R.w R.hw)
      have hn := congrArg P.map
        (relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h ν u hu R.w R.hw)
      simp only [P.map_comp] at hm hn
      apply (cancel_epi (P.map (H.map c))).1
      simpa only [P.map_comp] using hm.trans (by rw [hmvalues I R]; exact hn.symm)
    change P.map (δμ.app X) = P.map (δν.app X)
    apply (cancel_epi (P.map (H.map ((T.totalRightDerived L W).map e.hom)))).1
    have hμ := congrArg P.map (δμ.naturality e.hom)
    have hν := congrArg P.map (δν.naturality e.hom)
    simp only [Functor.comp_map, P.map_comp] at hμ hν
    simpa only [Functor.comp_map, P.map_comp] using hμ.trans (by rw [hi]; exact hν.symm)

end CategoryTheory.Functor
