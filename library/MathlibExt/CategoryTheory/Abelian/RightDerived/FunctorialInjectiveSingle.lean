/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua

The selected-resolution and degree-zero unit chases use the native
injective-resolution augmentation, the unbounded derived unit, and the
canonical extension-by-zero comparison.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.FunctorialInjectiveModel
public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Ordinary right-derived values of a single coefficient

For an unbounded right-derived functor with a genuine universal unit, an
actual injective resolution of `X` computes the image of `X[0]`. Its degree
`n` cohomology is the ordinary right-derived value `RⁿF(X)`. The model-unit
isomorphism is earned from functorial injective replacements and finite
cohomological dimension, rather than assumed as a comparison certificate.

The comparison keeps the actual augmentation and coefficient maps. In degree
zero it identifies the ordinary map `F(X) → R⁰F(X)` with the actual derived
unit on the class of the single coefficient.
-/

@[expose] public section
noncomputable section

open CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory C] [HasDerivedCategory D]

variable (F : C ⥤ D) [F.Additive] (d : ℕ)
  (hF : FunctorFamily.VanishesAbove F.rightDerived d)
  (ρ : CochainComplex C ℤ ⥤ CochainComplex (InjectiveObject C) ℤ)
  (ι : 𝟭 (CochainComplex C ℤ) ⟶ ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C)
      (ComplexShape.up ℤ)))
  (hι : ∀ K : CochainComplex C ℤ, QuasiIso (ι.app K))

variable (RF : DerivedCategory C ⥤ DerivedCategory D)
  (ε : (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⟶ DerivedCategory.Q
      ⋙ RF) [RF.IsRightDerivedFunctor ε (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]

/-- If the ordinary right-derived values of an additive `F` vanish above
`d`, and `ρ` is a functorial injective replacement with natural
quasi-isomorphism `ι` on all integer complexes, the universal derived unit
`ε` of `RF` computes `RF(X[0])` as the class of termwise `F` on any chosen
injective resolution of `X`. The comparison uses the resolution augmentation
and the computed unit on its extended injective complex. -/
def rightDerivedSingleResolutionIso {X : C} (I : InjectiveResolution X) :
    RF.obj ((DerivedCategory.singleFunctor C 0).obj X) ≅ (Functor.mapHomologicalComplex F
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj I.cochainComplex := by
  letI := isIso_unit_of_injective F d hF ρ ι hι RF ε I.cochainComplex
  haveI : IsIso (DerivedCategory.Q.map I.ι') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 inferInstance
  exact RF.mapIso ((DerivedCategory.singleFunctorIsoCompQ C 0).app X ≪≫
      asIso (DerivedCategory.Q.map I.ι')) ≪≫ (asIso (ε.app I.cochainComplex)).symm

include d hF ρ ι hι in
/-- The single-coefficient unit followed by the resolution comparison is
the actual image of the resolution augmentation. -/
lemma rightDerivedSingleResolutionIso_unit {X : C} (I : InjectiveResolution X) :
    ε.app ((CochainComplex.singleFunctor C 0).obj X) ≫
        RF.map ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X) ≫
        (rightDerivedSingleResolutionIso F d hF ρ ι hι RF ε I).hom =
      (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map I.ι' := by
  letI := isIso_unit_of_injective F d hF ρ ι hι RF ε I.cochainComplex
  let e := (DerivedCategory.singleFunctorIsoCompQ C 0).app X
  have hc : RF.map e.inv ≫ RF.map (e.hom ≫ DerivedCategory.Q.map I.ι') =
      RF.map (DerivedCategory.Q.map I.ι') := by
    rw [← RF.map_comp, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  change ε.app _ ≫ RF.map e.inv ≫
    (RF.map (e.hom ≫ DerivedCategory.Q.map I.ι') ≫ CategoryTheory.inv (ε.app I.cochainComplex)) = _
  have hnat :
      (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map I.ι' ≫
          ε.app I.cochainComplex =
        ε.app ((CochainComplex.singleFunctor C 0).obj X) ≫
          RF.map (DerivedCategory.Q.map I.ι') := ε.naturality I.ι'
  calc
    _ = ε.app _ ≫ RF.map (DerivedCategory.Q.map I.ι') ≫ CategoryTheory.inv (ε.app I.cochainComplex)
        := by
      rw [← Category.assoc (RF.map e.inv), hc]
    _ = ((Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map I.ι' ≫ ε.app
        I.cochainComplex) ≫ CategoryTheory.inv (ε.app I.cochainComplex) := by
      rw [← Category.assoc]
      exact congrArg (fun g => g ≫ CategoryTheory.inv (ε.app I.cochainComplex)) hnat.symm
    _ = (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map I.ι' := by rw
        [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

include d hF ρ ι hι in
/-- The resolution-model comparison retains every actual coefficient map
and every compatible morphism of the chosen injective resolutions. -/
lemma rightDerivedSingleResolutionIso_naturality
    {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : I.Hom J f) :
    RF.map ((DerivedCategory.singleFunctor C 0).map f) ≫
        (rightDerivedSingleResolutionIso F d hF ρ ι hι RF ε J).hom =
      (rightDerivedSingleResolutionIso F d hF ρ ι hι RF ε I).hom ≫ (Functor.mapHomologicalComplex F
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map φ.hom' := by
  letI := isIso_unit_of_injective F d hF ρ ι hι RF ε I.cochainComplex
  letI := isIso_unit_of_injective F d hF ρ ι hι RF ε J.cochainComplex
  let s := DerivedCategory.singleFunctorIsoCompQ C 0
  have hs : (DerivedCategory.singleFunctor C 0).map f ≫
      (s.hom.app Y ≫ DerivedCategory.Q.map J.ι') =
    (s.hom.app X ≫ DerivedCategory.Q.map I.ι') ≫ DerivedCategory.Q.map φ.hom' := by
    calc
      _ = (s.hom.app X ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f)) ≫
          DerivedCategory.Q.map J.ι' := by
            rw [← Category.assoc, s.hom.naturality]
            rfl
      _ = s.hom.app X ≫ DerivedCategory.Q.map
          ((CochainComplex.singleFunctor C 0).map f ≫ J.ι') := by
        rw [Category.assoc, ← DerivedCategory.Q.map_comp]
      _ = s.hom.app X ≫ DerivedCategory.Q.map (I.ι' ≫ φ.hom') := by
        rw [φ.ι'_comp_hom']
      _ = _ := by rw [DerivedCategory.Q.map_comp, Category.assoc]
  have hr : RF.map ((DerivedCategory.singleFunctor C 0).map f) ≫
      RF.map (s.hom.app Y ≫ DerivedCategory.Q.map J.ι') =
    RF.map (s.hom.app X ≫ DerivedCategory.Q.map I.ι') ≫
      RF.map (DerivedCategory.Q.map φ.hom') :=
    (RF.map_comp _ _).symm.trans ((congrArg RF.map hs).trans (RF.map_comp _ _))
  have hnat :
      (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map φ.hom' ≫
          ε.app J.cochainComplex =
        ε.app I.cochainComplex ≫ RF.map (DerivedCategory.Q.map φ.hom') :=
    ε.naturality φ.hom'
  have hu := congrArg (fun g => CategoryTheory.inv (ε.app I.cochainComplex) ≫ g ≫
      CategoryTheory.inv (ε.app J.cochainComplex)) hnat.symm
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id,
    Category.comp_id] at hu
  change RF.map ((DerivedCategory.singleFunctor C 0).map f) ≫
      (RF.map (s.hom.app Y ≫ DerivedCategory.Q.map J.ι') ≫
        CategoryTheory.inv (ε.app J.cochainComplex)) =
    (RF.map (s.hom.app X ≫ DerivedCategory.Q.map I.ι') ≫
      CategoryTheory.inv (ε.app I.cochainComplex)) ≫ (Functor.mapHomologicalComplex F
          (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).map φ.hom'
  calc
    _ = (RF.map (s.hom.app X ≫ DerivedCategory.Q.map I.ι') ≫
        RF.map (DerivedCategory.Q.map φ.hom')) ≫ CategoryTheory.inv (ε.app J.cochainComplex) := by
          rw [← Category.assoc, hr]
    _ = RF.map (s.hom.app X ≫ DerivedCategory.Q.map I.ι') ≫
        (CategoryTheory.inv (ε.app I.cochainComplex) ≫ (Functor.mapHomologicalComplex F
            (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q).map φ.hom') := by rw [Category.assoc, hu]
    _ = _ := (Category.assoc _ _ _).symm

private def mappedExtendedHomologyIso (K : CochainComplex C ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).mapIso
      ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).app K).symm ≪≫
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl

omit [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D] in
private lemma mappedExtendedHomologyIso_naturality
    {K L : CochainComplex C ℕ} (f : K ⟶ L) (n : ℕ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)) (n : ℤ) ≫
      (mappedExtendedHomologyIso F L n).hom =
    (mappedExtendedHomologyIso F K n).hom ≫
      homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n := by
  have hn := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.naturality f
  have hh := congrArg (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).map hn
  simp only [Functor.map_comp] at hh
  change homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)) (n : ℤ) ≫
      ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).map
        ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app L) ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).extendHomologyIso
          ComplexShape.embeddingUpNat rfl).hom) =
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).map
        ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app K) ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendHomologyIso
          ComplexShape.embeddingUpNat rfl).hom) ≫
      homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n
  simp only [Functor.comp_map] at hh
  calc
    _ = ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).map
        (((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app K)) ≫
        homologyMap (HomologicalComplex.extendMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f)
          ComplexShape.embeddingUpNat) (n : ℤ)) ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).extendHomologyIso
          ComplexShape.embeddingUpNat rfl).hom := by
      erw [← Category.assoc, hh]
      rfl
    _ = _ := by
      erw [Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality]
      exact (Category.assoc _ _ _).symm

/-- If the ordinary right-derived values of an additive `F` vanish above
`d`, and `ρ` gives functorial injective replacements with natural
quasi-isomorphism `ι` on all integer complexes, then for `RF` with universal
derived unit `ε`, each `Hⁿ(RF(X[0]))` is naturally isomorphic to `RⁿF(X)`
for `n : ℕ`, through any chosen injective resolution of `X`. -/
def rightDerivedSingleIsoOfResolution {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.homologyFunctor D (n : ℤ)).obj
        (RF.obj ((DerivedCategory.singleFunctor C 0).obj X)) ≅
      (F.rightDerived n).obj X :=
  (DerivedCategory.homologyFunctor D (n : ℤ)).mapIso
      (rightDerivedSingleResolutionIso F d hF ρ ι hι RF ε I) ≪≫
    (DerivedCategory.homologyFunctorFactors D (n : ℤ)).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex) ≪≫
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).mapIso
        ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).app I.cocomplex).symm ≪≫
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl) ≪≫
      (I.isoRightDerivedObj F n).symm

include d hF ρ ι hι in
/-- The ordinary/unbounded comparison is compatible with coefficient maps,
using the actual compatible morphism of injective resolutions. -/
lemma rightDerivedSingleIsoOfResolution_naturality
    {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : I.Hom J f) (n : ℕ) :
    (DerivedCategory.homologyFunctor D (n : ℤ)).map
        (RF.map ((DerivedCategory.singleFunctor C 0).map f)) ≫
      (rightDerivedSingleIsoOfResolution F d hF ρ ι hι RF ε J n).hom =
    (rightDerivedSingleIsoOfResolution F d hF ρ ι hι RF ε I n).hom ≫
      (F.rightDerived n).map f := by
  have h₁ := congrArg (DerivedCategory.homologyFunctor D (n : ℤ)).map
    (rightDerivedSingleResolutionIso_naturality F d hF ρ ι hι RF ε I J f φ)
  simp only [Functor.map_comp] at h₁
  have h₂ := (DerivedCategory.homologyFunctorFactors D (n : ℤ)).hom.naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom')
  have h₃ := mappedExtendedHomologyIso_naturality F φ.hom n
  have h₄ := InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ.hom
    (by
      have hcomm := φ.ι_f_zero_comp_hom_f_zero
      erw [CochainComplex.single₀_map_f_zero] at hcomm
      exact hcomm) F n
  dsimp only [rightDerivedSingleIsoOfResolution, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  simp only [Functor.comp_map, Category.assoc] at h₂ h₄ ⊢
  erw [reassoc_of% h₁, reassoc_of% h₂]
  change (homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom') ≫
      (mappedExtendedHomologyIso F J.cocomplex n).hom = _ at h₃
  have h₃a := congrArg (fun k => k ≫ (J.isoRightDerivedObj F n).inv) h₃
  have h₄a := congrArg (fun k => (mappedExtendedHomologyIso F I.cocomplex n).hom ≫ k) h₄.symm
  have htail := h₃a.trans ((Category.assoc _ _ _).trans h₄a)
  let Hn := homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)
  let a' := Hn.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom')
  let b' := (Hn.mapIso ((F.mapHomologicalComplexExtendIso
    ComplexShape.embeddingUpNat).app J.cocomplex).symm).hom
  let c' := (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom
  let d' := (J.isoRightDerivedObj F n).inv
  have he : a' ≫ b' ≫ c' ≫ d' = (a' ≫ b' ≫ c') ≫ d' :=
    ((Category.assoc a' (b' ≫ c') d').trans
      (congrArg (fun k => a' ≫ k) (Category.assoc b' c' d'))).symm
  simpa only [a', b', c', d', Hn, mappedExtendedHomologyIso, Iso.trans_hom, Category.assoc] using!
    congrArg (fun k =>
      (DerivedCategory.homologyFunctor D (n : ℤ)).map
          (rightDerivedSingleResolutionIso F d hF ρ ι hι RF ε I).hom ≫
        (DerivedCategory.homologyFunctorFactors D (n : ℤ)).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex) ≫ k) (he.trans htail)

private def singleCyclesHom (X : C) :
    F.obj X ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor C 0).obj X)).cycles 0 :=
  HomologicalComplex.liftCycles _
    (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv)
    1 (by simp) (by simp)

omit [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D] in
private lemma singleCyclesHom_iCycles (X : C) :
    singleCyclesHom F X ≫ HomologicalComplex.iCycles _ 0 =
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

omit [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D] in
private lemma resolution_zero_component {X : C} (I : InjectiveResolution X) :
    F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι').f 0 ≫
      ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app I.cocomplex).f 0 ≫
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
        ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom = F.map (I.ι.f 0) := by
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X
  let x := I.cochainComplexXIso 0 0 rfl
  let y :
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat).X 0 ≅ F.obj (I.cocomplex.X 0) :=
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
      ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  let e :
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat).X 0 ≅ F.obj (I.cochainComplex.X 0) :=
    (HomologicalComplex.eval D (ComplexShape.up ℤ) 0).mapIso
      ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).app I.cocomplex)
  have he : e.hom ≫ F.map x.hom = y.hom :=
    F.mapHomologicalComplexExtendIso_hom_app_f ComplexShape.embeddingUpNat I.cocomplex
      0 0 rfl
  have hinv : e.inv ≫ y.hom = F.map x.hom :=
    (congrArg (fun f => e.inv ≫ f) he.symm).trans (e.inv_hom_id_assoc _)
  have hcomponent : I.ι'.f 0 = s.hom ≫ I.ι.f 0 ≫ x.inv := I.ι'_f_zero
  have haug : s.inv ≫ I.ι'.f 0 = I.ι.f 0 ≫ x.inv :=
    (congrArg (fun f => s.inv ≫ f) hcomponent).trans (s.inv_hom_id_assoc _)
  change F.map s.inv ≫ F.map (I.ι'.f 0) ≫ e.inv ≫ y.hom = _
  calc
    _ = F.map (I.ι.f 0 ≫ x.inv) ≫ e.inv ≫ y.hom := by
      have hm : F.map s.inv ≫ F.map (I.ι'.f 0) = F.map (I.ι.f 0 ≫ x.inv) :=
        (F.map_comp _ _).symm.trans (congrArg F.map haug)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ e.inv ≫ y.hom) hm)
    _ = F.map (I.ι.f 0) ≫ (F.map x.inv ≫ (e.inv ≫ y.hom)) := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (I.ι.f 0) ≫ (F.map x.inv ≫ F.map x.hom) :=
      congrArg (fun f => F.map (I.ι.f 0) ≫ F.map x.inv ≫ f) hinv
    _ = F.map (I.ι.f 0) := by
      rw [← F.map_comp, x.inv_hom_id, F.map_id, Category.comp_id]

omit [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D] in
private lemma resolution_zero_cycles {X : C} (I : InjectiveResolution X) :
    singleCyclesHom F X ≫ cyclesMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι' ≫
        (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app I.cocomplex) 0 ≫
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendCyclesIso
        ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom =
    I.toRightDerivedZero' F := by
  apply (cancel_mono (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).iCycles 0)).1
  erw [Category.assoc, Category.assoc, HomologicalComplex.extendCyclesIso_hom_iCycles]
  erw [HomologicalComplex.cyclesMap_i_assoc, ← Category.assoc,
    singleCyclesHom_iCycles, I.toRightDerivedZero'_comp_iCycles]
  erw [HomologicalComplex.comp_f, Category.assoc]
  exact resolution_zero_component F I

/-- The actual map from `F(X)` to degree-zero cohomology of the unbounded
derived image of `X[0]`, through its derived unit. -/
def rightDerivedSingleZeroUnit (X : C) :
    F.obj X ⟶ (DerivedCategory.homologyFunctor D 0).obj
      (RF.obj ((DerivedCategory.singleFunctor C 0).obj X)) :=
  HomologicalComplex.liftCycles _
    (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv)
      1 (by simp) (by simp) ≫ HomologicalComplex.homologyπ _ 0 ≫
    (DerivedCategory.homologyFunctorFactors D 0).inv.app _ ≫
    (DerivedCategory.homologyFunctor D 0).map
      (ε.app ((CochainComplex.singleFunctor C 0).obj X) ≫
        RF.map ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X))

include d hF ρ ι hι in
/-- The ordinary/unbounded comparison in degree zero carries the actual
derived unit to the native map `toRightDerivedZero`. -/
lemma rightDerivedSingleZeroUnit_comp_comparison {X : C} (I : InjectiveResolution X) :
    rightDerivedSingleZeroUnit F RF ε X ≫
      (rightDerivedSingleIsoOfResolution F d hF ρ ι hι RF ε I 0).hom =
    F.toRightDerivedZero.app X := by
  let S : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj X
  let FS : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S
  let FI : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  let g : FS ⟶ FI := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι'
  let t : FI ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extend
      ComplexShape.embeddingUpNat :=
    (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app I.cocomplex
  have hunit := congrArg (DerivedCategory.homologyFunctor D 0).map
    (rightDerivedSingleResolutionIso_unit F d hF ρ ι hι RF ε I)
  simp only [Functor.map_comp] at hunit
  have hfactor :
      (DerivedCategory.homologyFunctorFactors D 0).inv.app FS ≫
        (DerivedCategory.homologyFunctor D 0).map (DerivedCategory.Q.map g) ≫
        (DerivedCategory.homologyFunctorFactors D 0).hom.app FI = homologyMap g 0 := by
    have hn :
        (DerivedCategory.homologyFunctor D 0).map (DerivedCategory.Q.map g) ≫
            (DerivedCategory.homologyFunctorFactors D 0).hom.app FI =
          (DerivedCategory.homologyFunctorFactors D 0).hom.app FS ≫ homologyMap g 0 :=
      (DerivedCategory.homologyFunctorFactors D 0).hom.naturality g
    exact (congrArg (fun f => (DerivedCategory.homologyFunctorFactors D 0).inv.app FS ≫ f)
      hn).trans (Iso.inv_hom_id_app_assoc _ _ _)
  have hπ : HomologicalComplex.homologyπ FS 0 ≫ homologyMap g 0 ≫ homologyMap t 0 ≫
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom =
    cyclesMap (g ≫ t) 0 ≫
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendCyclesIso
        ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom ≫
      HomologicalComplex.homologyπ _ 0 := by
    dsimp only [FS, FI, g, t]
    erw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_extendHomologyIso_hom,
      ← HomologicalComplex.cyclesMap_comp_assoc]
  dsimp only [rightDerivedSingleZeroUnit, rightDerivedSingleIsoOfResolution,
    mappedExtendedHomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hunit, reassoc_of% hfactor]
  change singleCyclesHom F X ≫ FS.homologyπ 0 ≫ homologyMap g 0 ≫ homologyMap t 0 ≫
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom ≫
        (I.isoRightDerivedObj F 0).inv = F.toRightDerivedZero.app X
  erw [reassoc_of% hπ]
  let a := singleCyclesHom F X
  let b := cyclesMap (g ≫ t) 0
  let c :=
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendCyclesIso
      ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom
  let k := ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyπ 0 ≫
    (I.isoRightDerivedObj F 0).inv
  have hcycles : a ≫ b ≫ c = I.toRightDerivedZero' F := resolution_zero_cycles F I
  exact (((Category.assoc a (b ≫ c) k).trans
    (congrArg (fun γ => a ≫ γ) (Category.assoc b c k))).symm.trans
      (congrArg (fun γ => γ ≫ k) hcycles)).trans (I.toRightDerivedZero_eq F).symm

section LeftExact

variable [PreservesFiniteLimits F]

/-- For a left-exact functor, degree-zero cohomology of the actual unbounded
derived image of `X[0]` is the original coefficient value `F(X)`. -/
def rightDerivedSingleZeroIsoOfResolution {X : C} (I : InjectiveResolution X) :
    (DerivedCategory.homologyFunctor D 0).obj
      (RF.obj ((DerivedCategory.singleFunctor C 0).obj X)) ≅ F.obj X :=
  rightDerivedSingleIsoOfResolution F d hF ρ ι hι RF ε I 0 ≪≫
    (F.rightDerivedZeroIsoSelf).app X

include d hF ρ ι hι in
/-- The inverse degree-zero comparison is precisely the actual derived
unit on the coefficient class. -/
lemma rightDerivedSingleZeroIsoOfResolution_inv {X : C} (I : InjectiveResolution X) :
    (rightDerivedSingleZeroIsoOfResolution F d hF ρ ι hι RF ε I).inv =
      rightDerivedSingleZeroUnit F RF ε X := by
  let e := rightDerivedSingleZeroIsoOfResolution F d hF ρ ι hι RF ε I
  apply (cancel_mono e.hom).1
  calc
    e.inv ≫ e.hom = 𝟙 (F.obj X) := e.inv_hom_id
    _ = F.toRightDerivedZero.app X ≫ (F.rightDerivedZeroIsoSelf).hom.app X :=
      (Iso.inv_hom_id_app F.rightDerivedZeroIsoSelf X).symm
    _ = rightDerivedSingleZeroUnit F RF ε X ≫
        (rightDerivedSingleIsoOfResolution F d hF ρ ι hι RF ε I 0).hom ≫
        (F.rightDerivedZeroIsoSelf).hom.app X := by
          rw [← Category.assoc, rightDerivedSingleZeroUnit_comp_comparison]
    _ = rightDerivedSingleZeroUnit F RF ε X ≫ e.hom := by
      dsimp only [e, rightDerivedSingleZeroIsoOfResolution, Iso.trans_hom]
      rfl

end LeftExact

end CategoryTheory.Functor
