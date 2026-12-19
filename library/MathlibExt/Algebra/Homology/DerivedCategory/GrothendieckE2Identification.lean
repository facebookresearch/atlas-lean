/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckSpectralObject
public import MathlibExt.Algebra.Homology.DerivedCategory.ConcentratedSingleIso
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleHyperderivedComputation

/-!
# Ordinary right-derived identification of the actual Grothendieck page

The native page-two component on the original mapped-resolution spectral object is
`RᵖG(RᑫF(X))`. The identification passes through the actual t-structure interval,
the original homology of `F(Iₓ)`, and the native hyperderived single-object computation.

Under source-injective coefficient acyclicity, the full endpoint interval identifies
with the original `Rⁿ(F ⋙ G)(X)` model. This endpoint computation does not assert convergence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- The original hyperderived truncation interval computes right derivation of
the original degree-`q` cohomology object. -/
def grothendieckIntervalRightDerivedIso (A : DerivedCategory.Plus D) (p : ℕ) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + q)).obj
        (G.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.cohomologySliceFunctor q).obj A)) ≅
      (G.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor D q).obj A) :=
  (DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + q)).mapIso
      (G.rightDerivedFunctorPlus.mapIso
        (DerivedCategory.Plus.cohomologySliceSingleIso A q)) ≪≫
    G.shiftedSingleRightDerivedIso ((DerivedCategory.Plus.homologyFunctor D q).obj A)
      (injectiveResolution ((DerivedCategory.Plus.homologyFunctor D q).obj A)) p q

/-- The interval right-derived identification preserves the actual coefficient map. -/
theorem grothendieckIntervalRightDerivedIso_hom_naturality
    {A B : DerivedCategory.Plus D} (f : A ⟶ B) (p : ℕ) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + q)).map
        (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.cohomologySliceFunctor q).map f)) ≫
        (grothendieckIntervalRightDerivedIso G B p q).hom =
      (grothendieckIntervalRightDerivedIso G A p q).hom ≫
        (G.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor D q).map f) := by
  let H := DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + q)
  let Fq := DerivedCategory.Plus.homologyFunctor D q
  let a := injectiveResolution (Fq.obj A)
  let b := injectiveResolution (Fq.obj B)
  let φ := InjectiveResolution.desc (Fq.map f) b a
  have hφ := InjectiveResolution.desc_commutes_zero (Fq.map f) b a
  have h₁ := congrArg (fun v => H.map (G.rightDerivedFunctorPlus.map v))
    (DerivedCategory.Plus.cohomologySliceSingleIso_hom_naturality q f)
  simp only [Functor.map_comp] at h₁
  have h₂ := shiftedSingleRightDerivedIso_hom_naturality G (Fq.map f) a b φ hφ p q
  change H.map (G.rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.cohomologySliceFunctor q).map f)) ≫
      (H.map (G.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.cohomologySliceSingleIso B q).hom) ≫
        (shiftedSingleRightDerivedIso G (Fq.obj B) b p q).hom) =
    (H.map (G.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.cohomologySliceSingleIso A q).hom) ≫
      (shiftedSingleRightDerivedIso G (Fq.obj A) a p q).hom) ≫
      (G.rightDerived p).map (Fq.map f)
  calc
    _ = (H.map (G.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.cohomologySliceSingleIso A q).hom) ≫
        H.map (G.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor D q).map (Fq.map f)))) ≫
        (shiftedSingleRightDerivedIso G (Fq.obj B) b p q).hom := by
      simpa only [Category.assoc] using congrArg
        (fun v => v ≫ (shiftedSingleRightDerivedIso G (Fq.obj B) b p q).hom) h₁
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun v => H.map (G.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.cohomologySliceSingleIso A q).hom) ≫ v) h₂

end CategoryTheory.Functor

namespace CategoryTheory.InjectiveResolution

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- The original coefficient transformation on the zero-extended mapped resolution. -/
def mappedCochainPlusCoefficientMap {F' : C ⥤ D} [F'.Additive]
    (α : F ⟶ F') {X : C} (I : InjectiveResolution X) :
    mappedCochainPlus F I ⟶ mappedCochainPlus F' I :=
  ObjectProperty.homMk (HomologicalComplex.extendMap
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex)
    ComplexShape.embeddingUpNat)

/-- The original cohomology of the localized mapped resolution is `RᑫF(X)`. -/
def mappedCochainPlusHomologyIso {X : C} (I : InjectiveResolution X) (q : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (q : ℤ)).obj
        ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) ≅
      (F.rightDerived q).obj X :=
  CochainComplex.Plus.homologyQIso (mappedCochainPlus F I) (q : ℤ) ≪≫
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat rfl ≪≫ (I.isoRightDerivedObj F q).symm

/-- The original mapped-resolution homology comparison preserves a possibly
noninvertible coefficient transformation. -/
theorem mappedCochainPlusHomologyIso_coefficient
    {F' : C ⥤ D} [F'.Additive] (α : F ⟶ F') {X : C}
    (I : InjectiveResolution X) (q : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (q : ℤ)).map
        ((DerivedCategory.Plus.Q (C := D)).map (mappedCochainPlusCoefficientMap F α I)) ≫
        (mappedCochainPlusHomologyIso F' I q).hom =
      (mappedCochainPlusHomologyIso F I q).hom ≫ (NatTrans.rightDerived α q).app X := by
  let φ := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex
  let ψ := mappedCochainPlusCoefficientMap F α I
  let HN := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) q
  let HZ := HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (q : ℤ)
  let cI := CochainComplex.Plus.homologyQIso (mappedCochainPlus F I) (q : ℤ)
  let cJ := CochainComplex.Plus.homologyQIso (mappedCochainPlus F' I) (q : ℤ)
  let aI := ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
    ComplexShape.embeddingUpNat (by rfl : ComplexShape.embeddingUpNat.f q = (q : ℤ))
  let aJ := ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
    ComplexShape.embeddingUpNat (by rfl : ComplexShape.embeddingUpNat.f q = (q : ℤ))
  have h₁ := CochainComplex.Plus.homologyQIso_hom_naturality ψ (q : ℤ)
  have h₂ := HomologicalComplex.extendHomologyIso_hom_naturality φ
    ComplexShape.embeddingUpNat (by rfl : ComplexShape.embeddingUpNat.f q = (q : ℤ))
  have h₃ : HN.map φ ≫ (I.isoRightDerivedObj F' q).inv =
      (I.isoRightDerivedObj F q).inv ≫ (NatTrans.rightDerived α q).app X := by
    simp [InjectiveResolution.rightDerived_app_eq α I q, HN, φ, Category.assoc]
  simp only [mappedCochainPlusHomologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change _ ≫ cJ.hom ≫ aJ.hom ≫ (I.isoRightDerivedObj F' q).inv =
    cI.hom ≫ aI.hom ≫ (I.isoRightDerivedObj F q).inv ≫ _
  calc
    _ = ((DerivedCategory.Plus.homologyFunctor D (q : ℤ)).map
          ((DerivedCategory.Plus.Q (C := D)).map ψ) ≫ cJ.hom) ≫
        aJ.hom ≫ (I.isoRightDerivedObj F' q).inv := by simp only [Category.assoc]
    _ = (cI.hom ≫ HZ.map (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)) ≫
        aJ.hom ≫ (I.isoRightDerivedObj F' q).inv := by rw [h₁]
    _ = cI.hom ≫ (aI.hom ≫ HN.map φ) ≫ (I.isoRightDerivedObj F' q).inv := by
      simpa only [Category.assoc] using congrArg
        (fun v => cI.hom ≫ v ≫ (I.isoRightDerivedObj F' q).inv) h₂
    _ = (cI.hom ≫ aI.hom) ≫
        ((I.isoRightDerivedObj F q).inv ≫ (NatTrans.rightDerived α q).app X) := by
      simpa only [Category.assoc] using congrArg (fun v => (cI.hom ≫ aI.hom) ≫ v) h₃
    _ = _ := by simp only [Category.assoc]

/-- The actual degree-`q` truncation interval is the single object on `RᑫF(X)`. -/
def mappedCochainPlusSliceSingleIso {X : C} (I : InjectiveResolution X) (q : ℕ) :
    (DerivedCategory.Plus.cohomologySliceFunctor (q : ℤ)).obj
        ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) ≅
      (DerivedCategory.Plus.singleFunctor D (q : ℤ)).obj ((F.rightDerived q).obj X) :=
  DerivedCategory.Plus.cohomologySliceSingleIso
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) (q : ℤ) ≪≫
    (DerivedCategory.Plus.singleFunctor D (q : ℤ)).mapIso (mappedCochainPlusHomologyIso F I q)

/-- The actual native page-two component is `RᵖG(RᑫF(X))`, with the original
mapped-resolution homology and the native hyperderived single-object reader. -/
def originalGrothendieckE₂Iso {X : C} (I : InjectiveResolution X) (p q : ℕ) :
    ((originalGrothendieckSpectralSequence F G I).page 2).X ((p : ℤ), (q : ℤ)) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  G.grothendieckSpectralSequenceE₂IntervalIso
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) p q ≪≫
    G.grothendieckIntervalRightDerivedIso
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) p q ≪≫
    (G.rightDerived p).mapIso (mappedCochainPlusHomologyIso F I q)

/-- The actual page-two coefficient component, defined through the native
first-page interval chart and the original coefficient map. -/
def originalGrothendieckE₂CoefficientMap
    {F' : C ⥤ D} [F'.Additive] (α : F ⟶ F') {X : C}
    (I : InjectiveResolution X) (p q : ℕ) :
    ((originalGrothendieckSpectralSequence F G I).page 2).X ((p : ℤ), (q : ℤ)) ⟶
      ((originalGrothendieckSpectralSequence F' G I).page 2).X ((p : ℤ), (q : ℤ)) :=
  (G.grothendieckSpectralSequenceE₂IntervalIso
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) p q).hom ≫
    (DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + (q : ℤ))).map
      (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.cohomologySliceFunctor q).map
        ((DerivedCategory.Plus.Q (C := D)).map (mappedCochainPlusCoefficientMap F α I)))) ≫
    (G.grothendieckSpectralSequenceE₂IntervalIso
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F' I)) p q).inv

/-- This coefficient component is the component of the original spectral-object
coefficient map in the native first-page interval coordinates. -/
theorem originalGrothendieckE₂CoefficientMap_eq_spectralObject
    {F' : C ⥤ D} [F'.Additive] (α : F ⟶ F') {X : C}
    (I : InjectiveResolution X) (p q : ℕ) :
    originalGrothendieckE₂CoefficientMap F G α I p q =
      (G.grothendieckSpectralSequenceE₂IntervalIso
        ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) p q).hom ≫
      ((originalGrothendieckSpectralObjectCoefficientMap F G α I).hom
        ((p : ℤ) + (q : ℤ))).app
          (mk₁ (homOfLE (show (q : EInt) ≤ (((q : ℤ) + 1 : ℤ) : EInt) from by simp))) ≫
      (G.grothendieckSpectralSequenceE₂IntervalIso
        ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F' I)) p q).inv := by
  rfl

/-- A possibly noninvertible coefficient transformation acts on the actual
page-two term by `RᵖG` of its original `RᑫF` component. -/
theorem originalGrothendieckE₂Iso_coefficient_naturality
    {F' : C ⥤ D} [F'.Additive] (α : F ⟶ F') {X : C}
    (I : InjectiveResolution X) (p q : ℕ) :
    originalGrothendieckE₂CoefficientMap F G α I p q ≫
        (originalGrothendieckE₂Iso F' G I p q).hom =
      (originalGrothendieckE₂Iso F G I p q).hom ≫
        (G.rightDerived p).map ((NatTrans.rightDerived α q).app X) := by
  let A := (DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)
  let B := (DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F' I)
  let σ := (DerivedCategory.Plus.Q (C := D)).map (mappedCochainPlusCoefficientMap F α I)
  let eA := G.grothendieckSpectralSequenceE₂IntervalIso A p q
  let eB := G.grothendieckSpectralSequenceE₂IntervalIso B p q
  let aA := G.grothendieckIntervalRightDerivedIso A p q
  let aB := G.grothendieckIntervalRightDerivedIso B p q
  let bA := mappedCochainPlusHomologyIso F I q
  let bB := mappedCochainPlusHomologyIso F' I q
  let H := DerivedCategory.Plus.homologyFunctor E ((p : ℤ) + (q : ℤ))
  have h₁ := G.grothendieckIntervalRightDerivedIso_hom_naturality σ p q
  have h₂ := congrArg (G.rightDerived p).map
    (mappedCochainPlusHomologyIso_coefficient F α I q)
  simp only [Functor.map_comp] at h₂
  simp only [originalGrothendieckE₂CoefficientMap, originalGrothendieckE₂Iso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change eA.hom ≫ H.map (G.rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.cohomologySliceFunctor q).map σ)) ≫ aB.hom ≫
      (G.rightDerived p).map bB.hom =
    eA.hom ≫ aA.hom ≫ (G.rightDerived p).map bA.hom ≫
      (G.rightDerived p).map ((NatTrans.rightDerived α q).app X)
  calc
    _ = eA.hom ≫
        (aA.hom ≫ (G.rightDerived p).map
          ((DerivedCategory.Plus.homologyFunctor D q).map σ)) ≫
        (G.rightDerived p).map bB.hom := by
      simpa only [Category.assoc] using congrArg
        (fun v => eA.hom ≫ v ≫ (G.rightDerived p).map bB.hom) h₁
    _ = (eA.hom ≫ aA.hom) ≫
        ((G.rightDerived p).map bA.hom ≫
          (G.rightDerived p).map ((NatTrans.rightDerived α q).app X)) := by
      simpa only [Category.assoc] using congrArg (fun v => (eA.hom ≫ aA.hom) ≫ v) h₂
    _ = _ := by simp only [Category.assoc]

/-- The original full endpoint interval is the earned composite-derived homology
model; no convergence hypothesis or outcome is used. -/
def originalGrothendieckEndpointIso
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    ((originalGrothendieckSpectralObject F G I).H (n : ℤ)).obj
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
      ((F ⋙ G).rightDerived n).obj X :=
  G.grothendieckSpectralObjectIntervalIso
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) n ⊥ ⊤ bot_le ≪≫
    originalHyperderivedCompositeIso F G hA I n

end CategoryTheory.InjectiveResolution
