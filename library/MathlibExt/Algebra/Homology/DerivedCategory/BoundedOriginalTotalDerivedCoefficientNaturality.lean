/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BoundedOriginalTotalCoefficientNaturality

/-!
# Coefficient naturality of the computed original-total derived unit

For arbitrary additive $F,G:C\to D$ and $\eta:F\to G$, use the same original
bounded double complex, homology resolutions and augmentation. The actual
bounded coefficient map agrees with the native right-derived coefficient after
both computed model comparisons. Applying ordinary homology identifies the
same native unit-image square; no exactness assumption or output square is a
hypothesis.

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
local notation "QD" => (DerivedCategory.Plus.Q : CochainComplex.Plus D ⥤ DerivedCategory.Plus D)
local notation "JC" => boundedOriginalProductTotalPlus M hneg bound hbelow
local notation "cF" => boundedOriginalProductTotalCoefficientPlusIso F M hneg bound hbelow
local notation "cG" => boundedOriginalProductTotalCoefficientPlusIso G M hneg bound hbelow
local notation "rF" => boundedOriginalProductTotalRightDerivedPlusIso
  M hneg bound hbelow A hA α w R hR π hπ hzero F hI
local notation "rG" => boundedOriginalProductTotalRightDerivedPlusIso
  M hneg bound hbelow A hA α w R hR π hπ hzero G hI
local notation "χF" => boundedOriginalMappedProductTotalRightDerivedPlusIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI
local notation "χG" => boundedOriginalMappedProductTotalRightDerivedPlusIso
  G M hneg bound hbelow A hA α w R hR π hπ hzero hI
local notation "nη" η => boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η

/-- **Native coefficient on the same original total model.** The computed
comparison for $F$ followed by $R^+\eta$ equals the actual original-total
coefficient followed by the computed comparison for $G$. Here the input is
$K=A^{\mathrm{unop}}$ with its actual bound and derived image $Q_CK$.

Source: derived here. -/
lemma boundedOriginalMappedTotalRightDerivedPlusIso_coefficient (η : F ⟶ G) :
    χF.hom ≫ η.rightDerivedFunctorPlus.app (QC.obj K) = QD.map (nη η) ≫ χG.hom := by
  letI : QuasiIso
      (boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w).hom :=
    boundedOriginalProductTotalAugmentation_quasiIso M hneg bound hbelow A hA α w
      R hR π hπ hzero
  letI : ∀ i : ℤ, Injective (JC.obj.X i) :=
    boundedOriginalProductTotal_X_injective M hneg bound hbelow hI
  change (QD.map cF.inv ≫ rF.hom) ≫ η.rightDerivedFunctorPlus.app (QC.obj K) =
    QD.map (nη η) ≫ (QD.map cG.inv ≫ rG.hom)
  calc
    _ = QD.map cF.inv ≫ (rF.hom ≫ η.rightDerivedFunctorPlus.app (QC.obj K)) := by
      rw [Category.assoc]
    _ = QD.map cF.inv ≫ (QD.map (η.mapCochainComplexPlus.app JC) ≫ rG.hom) := by
      rw [F.boundedInjectiveModelDerivedPlusIso_coefficient]
    _ = QD.map (cF.inv ≫ η.mapCochainComplexPlus.app JC) ≫ rG.hom := by
      rw [QD.map_comp, Category.assoc]
    _ = QD.map (nη η ≫ cG.inv) ≫ rG.hom := by
      rw [boundedOriginalMappedTotalCoefficient_comparison_inv]
    _ = _ := by rw [QD.map_comp, Category.assoc]

/-- **Coefficient square for the actual native unit.** The original mapped
augmentations for $F,G$ satisfy their native right-derived coefficient square
through the two computed model comparisons. Both equalities are earned from the
same original augmentation, not supplied as premises.

Source: derived here. -/
lemma boundedOriginalMappedTotalRightDerivedPlusIso_unit_coefficient (η : F ⟶ G) :
    QD.map (boundedOriginalMappedProductTotalAugmentation
      F M hneg bound hbelow A hA α w) ≫ χF.hom ≫
        η.rightDerivedFunctorPlus.app (QC.obj K) =
      QD.map (η.mapCochainComplexPlus.app K) ≫
        QD.map (boundedOriginalMappedProductTotalAugmentation
          G M hneg bound hbelow A hA α w) ≫ χG.hom := by
  rw [boundedOriginalMappedTotalRightDerivedPlusIso_coefficient,
    ← Category.assoc, ← QD.map_comp,
    boundedOriginalMappedTotalCoefficient_augmentation, QD.map_comp, Category.assoc]

/-- **Ordinary homology coefficient square of the derived original total.**
Apply the native ordinary homology functor to the earned full model-coefficient
square. The source remains the derived image of the same original mapped total,
and the target remains ordinary homology of the actual bounded derived functor.

Source: derived here. -/
lemma boundedOriginalMappedTotalDerivedHomology_coefficient (η : F ⟶ G) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map (QD.map (nη η)) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map χG.hom =
        (DerivedCategory.Plus.homologyFunctor D n).map χF.hom ≫
          (DerivedCategory.Plus.homologyFunctor D n).map
            (η.rightDerivedFunctorPlus.app (QC.obj K)) := by
  have h := congrArg ((DerivedCategory.Plus.homologyFunctor D n).map)
    (boundedOriginalMappedTotalRightDerivedPlusIso_coefficient
      F G M hneg bound hbelow A hA α w R hR π hπ hzero hI η).symm
  simpa only [Functor.map_comp] using h

/-- **Ordinary homology of the original augmentation coefficient square.**
Apply the same native homology functor to the earned full original-unit square.
Both actual original augmentations and both computed model maps are retained;
no compatibility square or convergence result is a supplied premise.

Source: derived here. -/
lemma boundedOriginalMappedTotalDerivedHomology_unit_coefficient (η : F ⟶ G) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (QD.map (boundedOriginalMappedProductTotalAugmentation
          F M hneg bound hbelow A hA α w)) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map χF.hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (η.rightDerivedFunctorPlus.app (QC.obj K)) =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (QD.map (η.mapCochainComplexPlus.app K)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
            (QD.map (boundedOriginalMappedProductTotalAugmentation
              G M hneg bound hbelow A hA α w)) ≫
          (DerivedCategory.Plus.homologyFunctor D n).map χG.hom := by
  have h := congrArg ((DerivedCategory.Plus.homologyFunctor D n).map)
    (boundedOriginalMappedTotalRightDerivedPlusIso_unit_coefficient
      F G M hneg bound hbelow A hA α w R hR π hπ hzero hI η)
  simpa only [Functor.map_comp] using h

/-- **Coefficient square on actual ordinary total homology.** The map on
ordinary homology of the original mapped totals commutes with both computed
ordinary model comparisons and the native right-derived coefficient map. This
retains the actual original total, rather than only its derived image.

Source: derived here. -/
lemma boundedOriginalMappedTotalOrdinaryHomologyIso_coefficient (η : F ⟶ G) (n : ℤ) :
    homologyMap (nη η).hom n ≫
      (boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
        G M hneg bound hbelow A hA α w R hR π hπ hzero hI n).hom =
      (boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
        F M hneg bound hbelow A hA α w R hR π hπ hzero hI n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (η.rightDerivedFunctorPlus.app (QC.obj K)) := by
  letI : QuasiIso
      (boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w).hom :=
    boundedOriginalProductTotalAugmentation_quasiIso M hneg bound hbelow A hA α w
      R hR π hπ hzero
  letI : ∀ i : ℤ, Injective (JC.obj.X i) :=
    boundedOriginalProductTotal_X_injective M hneg bound hbelow hI
  let HH := HomologicalComplex.homologyFunctor D (.up ℤ) n
  let modelF := F.boundedInjectiveModelRightDerivedPlusCohomologyIso
    (boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w) n
  let modelG := G.boundedInjectiveModelRightDerivedPlusCohomologyIso
    (boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w) n
  have hcmp := congrArg (fun f => HH.map f.hom)
    (boundedOriginalMappedTotalCoefficient_comparison_inv F G M hneg bound hbelow η)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at hcmp
  change HH.map (nη η).hom ≫ (HH.map cG.inv.hom ≫ modelG.hom) =
    (HH.map cF.inv.hom ≫ modelF.hom) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        (η.rightDerivedFunctorPlus.app (QC.obj K))
  calc
    _ = (HH.map (nη η).hom ≫ HH.map cG.inv.hom) ≫ modelG.hom := by
      rw [Category.assoc]
    _ = (HH.map cF.inv.hom ≫ HH.map (η.mapCochainComplexPlus.app JC).hom) ≫ modelG.hom := by
      rw [hcmp]
    _ = HH.map cF.inv.hom ≫
        (HH.map (η.mapCochainComplexPlus.app JC).hom ≫ modelG.hom) := by
      rw [Category.assoc]
    _ = HH.map cF.inv.hom ≫ (modelF.hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (η.rightDerivedFunctorPlus.app (QC.obj K))) := by
      rw [F.boundedInjectiveModelRightDerivedPlusCohomologyIso_coefficient]
    _ = _ := by rw [Category.assoc]

end HomologicalComplex₂
