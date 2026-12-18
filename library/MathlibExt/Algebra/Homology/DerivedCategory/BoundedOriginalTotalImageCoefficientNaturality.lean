/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalTotalDerivedCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalTotalPostnikovUnitImage

/-!
# Coefficient naturality of original augmentation and native unit images

Let $K=A^{\mathrm{unop}}$ be the actual bounded cochain input, and let $Q_CK$ be
its derived image. For arbitrary additive $F,G:C\to D$ and $\eta:F\to G$, the
same original bounded double complex supplies the two mapped augmentations,
two ordinary model comparisons and two native units. The actual coefficient
square induces a map of original augmentation images. Native coefficient
naturality induces the corresponding unit-image map, and the computed image
isomorphisms identify those two maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [EnoughInjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F G : C ⥤ D) [F.Additive] [G.Additive]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))
  (A : ChainComplex Cᵒᵖ ℤ) (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))
  (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

variable (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
  (hR : ∀ q : ℤ, (R q).complex = B q)
  (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
  (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
  (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q)
  (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q)))

local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "JD" => boundedOriginalProductTotalPlus (mappedOriginalBicomplex F M)
  (mappedOriginalBicomplex_negative F M hneg) bound
  (mappedOriginalBicomplex_below F M bound hbelow)
local notation "hF" n => boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
local notation "uF" => boundedOriginalMappedProductTotalAugmentation
  F M hneg bound hbelow A hA α w
local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "uG" => boundedOriginalMappedProductTotalAugmentation
  G M hneg bound hbelow A hA α w
local notation "eF" n => boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
local notation "eG" n => boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
  G M hneg bound hbelow A hA α w R hR π hπ hzero hI n
local notation "ηF" n => F.rightDerivedPlusCohomologyUnit K n
local notation "ηG" n => G.rightDerivedPlusCohomologyUnit K n
local notation "cF" n => boundedOriginalTotalAugmentationImageIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
local notation "cG" n => boundedOriginalTotalAugmentationImageIso
  G M hneg bound hbelow A hA α w R hR π hπ hzero hI n

/-- **Actual ordinary augmentation coefficient square.** For the same original
input $K$, use ordinary homology of $\eta_K$ on the sources and ordinary homology
of the actual original-total coefficient on the targets. The square follows
from the earned original augmentation naturality.

Source: derived here. -/
def boundedOriginalAugmentationCoefficientArrow (η : F ⟶ G) (n : ℤ) :
    Arrow.mk (homologyMap uF.hom n) ⟶ Arrow.mk (homologyMap uG.hom n) :=
  Arrow.homMk
    (homologyMap (η.mapCochainComplexPlus.app K).hom n)
    (homologyMap (boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η).hom n)
    (by
      have h := congrArg (fun f => homologyMap f.hom n)
        (boundedOriginalMappedTotalCoefficient_augmentation
          F G M hneg bound hbelow A hA α w η)
      simp only [ObjectProperty.FullSubcategory.comp_hom, homologyMap_comp] at h
      exact h.symm)

/-- **Actual native unit coefficient square.** The source coefficient is again
ordinary homology of $\eta_K$, while the target coefficient is ordinary homology
of the native $R^+\eta$ map on $Q_CK$. Native unit naturality proves the square.

Source: derived here. -/
def boundedOriginalNativeUnitCoefficientArrow (η : F ⟶ G) (n : ℤ) :
    Arrow.mk (ηF n) ⟶ Arrow.mk (ηG n) :=
  Arrow.homMk
    (homologyMap (η.mapCochainComplexPlus.app K).hom n)
    ((DerivedCategory.Plus.homologyFunctor D n).map
      (η.rightDerivedFunctorPlus.app (QC.obj K)))
    (F.rightDerivedPlusCohomologyUnit_coefficient η K n)

/-- **Coefficient map on the original augmentation images.** Apply the existing
native image functor to the actual original augmentation coefficient square.
The source and target remain images of the original mapped augmentations.

Source: derived here. -/
def boundedOriginalAugmentationImageCoefficient (η : F ⟶ G) (n : ℤ) :
    image (homologyMap uF.hom n) ⟶ image (homologyMap uG.hom n) :=
  (im D).map (boundedOriginalAugmentationCoefficientArrow
    F G M hneg bound hbelow A hA α w η n)

/-- **Coefficient map on the native unit images.** Apply the same native image
functor to the native unit coefficient square, retaining the actual native units
on the same original bounded cochain input.

Source: derived here. -/
def boundedOriginalNativeUnitImageCoefficient (η : F ⟶ G) (n : ℤ) :
    image (ηF n) ⟶ image (ηG n) :=
  (im D).map (boundedOriginalNativeUnitCoefficientArrow
    F G bound A hA η n)

/-- **The computed ordinary model arrow.** Identity on the actual source
homology and the computed original-total comparison give the arrow isomorphism
from the original augmentation to its native unit.

Source: derived here. -/
def boundedOriginalAugmentationUnitArrowIso (n : ℤ) :
    Arrow.mk (homologyMap uF.hom n) ≅ Arrow.mk (ηF n) :=
  Arrow.isoMk (Iso.refl _) (eF n) (by
    simpa only [Iso.refl_hom, Category.id_comp] using
      (boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
        F M hneg bound hbelow A hA α w R hR π hπ hzero hI n).symm)

/-- **Coefficient naturality before taking images.** The two actual original
augmentation squares commute with the two computed model arrow isomorphisms.
Source components are the same ordinary homology coefficient; target components
are the earned ordinary model-coefficient square.

Source: derived here. -/
lemma boundedOriginalAugmentationUnitArrowIso_coefficient (η : F ⟶ G) (n : ℤ) :
    boundedOriginalAugmentationCoefficientArrow
        F G M hneg bound hbelow A hA α w η n ≫
      (boundedOriginalAugmentationUnitArrowIso
        G M hneg bound hbelow A hA α w R hR π hπ hzero hI n).hom =
      (boundedOriginalAugmentationUnitArrowIso
        F M hneg bound hbelow A hA α w R hR π hπ hzero hI n).hom ≫
        boundedOriginalNativeUnitCoefficientArrow F G bound A hA η n := by
  apply Arrow.hom_ext
  · change homologyMap (η.mapCochainComplexPlus.app K).hom n ≫ 𝟙 _ =
      𝟙 _ ≫ homologyMap (η.mapCochainComplexPlus.app K).hom n
    simp only [Category.comp_id, Category.id_comp]
  · exact boundedOriginalMappedTotalOrdinaryHomologyIso_coefficient
      F G M hneg bound hbelow A hA α w R hR π hπ hzero hI η n

/-- **The actual image square commutes.** The computed original-augmentation
image comparison identifies the original-total coefficient map with the native
unit-image coefficient map. This follows by applying the native image functor
to the earned arrow square, without any supplied image or compatibility outcome.

Source: derived here. -/
lemma boundedOriginalAugmentationImageIso_coefficient (η : F ⟶ G) (n : ℤ) :
    boundedOriginalAugmentationImageCoefficient
        F G M hneg bound hbelow A hA α w η n ≫ (cG n).hom =
      (cF n).hom ≫ boundedOriginalNativeUnitImageCoefficient F G bound A hA η n := by
  have h := congrArg ((im D).map)
    (boundedOriginalAugmentationUnitArrowIso_coefficient
      F G M hneg bound hbelow A hA α w R hR π hπ hzero hI η n)
  simpa only [Functor.map_comp] using h

/-- **Original image factorization retains the coefficient.** The map on
original augmentation images carries the original factorization from
$H^n(F(K))$ to ordinary homology of $\eta_K$ followed by the target factorization.

Source: derived here. -/
lemma boundedOriginalAugmentationImageCoefficient_factor (η : F ⟶ G) (n : ℤ) :
    factorThruImage (homologyMap uF.hom n) ≫
        boundedOriginalAugmentationImageCoefficient
          F G M hneg bound hbelow A hA α w η n =
      homologyMap (η.mapCochainComplexPlus.app K).hom n ≫
        factorThruImage (homologyMap uG.hom n) :=
  image.factor_map (boundedOriginalAugmentationCoefficientArrow
    F G M hneg bound hbelow A hA α w η n)

/-- **Original image inclusion retains the actual total map.** The induced
image coefficient is compatible with the two original image inclusions and the
ordinary homology of the actual mapped-total coefficient.

Source: derived here. -/
lemma boundedOriginalAugmentationImageCoefficient_ι (η : F ⟶ G) (n : ℤ) :
    boundedOriginalAugmentationImageCoefficient
        F G M hneg bound hbelow A hA α w η n ≫ image.ι (homologyMap uG.hom n) =
      image.ι (homologyMap uF.hom n) ≫
        homologyMap (boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η).hom n :=
  image.map_ι (boundedOriginalAugmentationCoefficientArrow
    F G M hneg bound hbelow A hA α w η n)

end HomologicalComplex₂
