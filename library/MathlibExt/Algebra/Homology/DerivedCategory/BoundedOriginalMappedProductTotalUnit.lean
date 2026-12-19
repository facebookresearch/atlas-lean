/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BoundedTotalCoefficientAugmentation
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalProductTotalUnit

/-!
# The original mapped product total and the actual derived unit

For the original bounded bicomplex $M$, recorded resolution fields earn
its coaugmentation quasi-isomorphism and injective original total terms.
Additivity of $F$ also earns the finite-total coefficient isomorphism.
Combining these gives the full bounded derived-category comparison
$\operatorname{Tot}(F^{\mathrm{op}}M)^{\mathrm{unop}}\cong R^+F(A^{\mathrm{unop}})$.

The coaugmentation on the left is the literal original row-zero total
coaugmentation formed from the mapped cells and original mapped row map.
Its comparison followed by the derived chart is exactly the actual native
complex-level unit. No exactness of $F$ is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
variable (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))

local notation "MF" => mappedOriginalBicomplex F M
local notation "hnF" => mappedOriginalBicomplex_negative F M hneg
local notation "hbF" => mappedOriginalBicomplex_below F M bound hbelow
local notation "JC" => boundedOriginalProductTotalPlus M hneg bound hbelow
local notation "JD" => boundedOriginalProductTotalPlus MF hnF bound hbF

/-- **The original coefficient chart in the bounded category.** Both
underlying complexes and their original termwise bounds are retained.

Source: derived here.
-/
def boundedOriginalProductTotalCoefficientPlusIso :
    F.mapCochainComplexPlus.obj JC ≅ JD :=
  ObjectProperty.isoMk _ (boundedOriginalProductTotalCoefficientIso F M hneg bound hbelow)

variable (A : ChainComplex Cᵒᵖ ℤ)
variable (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))
variable (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "uC" => boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w

/-- **The literal original mapped total augmentation.** Apply the
row-zero total augmentation construction directly to the mapped bicomplex,
mapped original complex and mapped original row map, then unop.

Source: derived here.
-/
include α w in
def boundedOriginalMappedProductTotalAugmentation : F.mapCochainComplexPlus.obj K ⟶ JD := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  letI : MF.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support MF hnF bound hbF
  exact ObjectProperty.homMk ((unopFunctor D (.down ℤ)).map
    (rowZeroTotalAugmentationToOriginal MF ((F.op.mapHomologicalComplex (.down ℤ)).obj A)
      (mappedOriginalRowAugmentation F M A α) (mappedOriginalRowAugmentation_condition F M A α w)).op)

/-- **The literal augmentation agrees with original coefficient
transport.** It is exactly $F(u_C)$ followed by the earned original
finite-total coefficient chart; no expected augmentation square is assumed.

Source: derived here.
-/
lemma boundedOriginalMappedProductTotalAugmentation_eq :
    boundedOriginalMappedProductTotalAugmentation F M hneg bound hbelow A hA α w =
      F.mapCochainComplexPlus.map uC ≫ (boundedOriginalProductTotalCoefficientPlusIso F M hneg bound hbelow).hom := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  letI : MF.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support MF hnF bound hbF
  apply (CochainComplex.Plus.ι D).map_injective
  exact (boundedOriginalProductTotalCoefficientIso_augmentation F M A α w hneg bound hbelow).symm

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

variable (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
variable (hR : ∀ q : ℤ, (R q).complex = B q)
variable (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
variable (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
variable (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q)
variable (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q)))
variable [EnoughInjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "QD" => (DerivedCategory.Plus.Q : CochainComplex.Plus D ⥤ DerivedCategory.Plus D)
local notation "cF" => boundedOriginalProductTotalCoefficientPlusIso F M hneg bound hbelow
local notation "rF" => boundedOriginalProductTotalRightDerivedPlusIso M hneg bound hbelow A hA α w
  R hR π hπ hzero F hI

/-- **The full original mapped-total right-derived comparison.** Its
source is the original total of the mapped cells. Its native model
comparison uses the same original coaugmentation and injective total.

Source: derived here.
-/
include α w R hR π hπ hzero hI in
def boundedOriginalMappedProductTotalRightDerivedPlusIso :
    QD.obj JD ≅ F.rightDerivedFunctorPlus.obj (QC.obj K) := QD.mapIso cF.symm ≪≫ rF

/-- **The actual original mapped-total complex-level unit identity.**
The literal mapped coaugmentation followed by the full comparison is
exactly the native bounded right-derived unit on the original complex $K$.

Source: derived here.
-/
lemma boundedOriginalMappedProductTotalRightDerivedPlusIso_unit :
    QD.map (boundedOriginalMappedProductTotalAugmentation F M hneg bound hbelow A hA α w) ≫
        (boundedOriginalMappedProductTotalRightDerivedPlusIso F M hneg bound hbelow A hA α w
          R hR π hπ hzero hI).hom = F.rightDerivedFunctorPlusUnit.app K := by
  rw [boundedOriginalMappedProductTotalAugmentation_eq]
  change QD.map (F.mapCochainComplexPlus.map uC ≫ cF.hom) ≫ (QD.map cF.inv ≫ rF.hom) = _
  calc
    _ = (QD.map (F.mapCochainComplexPlus.map uC) ≫
        (QD.map cF.hom ≫ QD.map cF.inv)) ≫ rF.hom := by
      simp only [QD.map_comp, Category.assoc]
    _ = QD.map (F.mapCochainComplexPlus.map uC) ≫ rF.hom := by
      rw [← QD.map_comp, Iso.hom_inv_id, QD.map_id, Category.comp_id]
    _ = _ := boundedOriginalProductTotalRightDerivedPlusIso_unit
      M hneg bound hbelow A hA α w R hR π hπ hzero F hI

local notation "hcF" n => (HomologicalComplex.homologyFunctor D (.up ℤ) n).mapIso
  (boundedOriginalProductTotalCoefficientIso F M hneg bound hbelow)
local notation "rhF" n => boundedOriginalProductTotalRightDerivedPlusHomologyIso
  M hneg bound hbelow A hA α w R hR π hπ hzero F hI n

/-- **Ordinary homology of the original mapped total computes $R^+F$.**
The target is the same native derived object; the source is the actual
ordinary homology of the original mapped-cell total.

Source: derived here.
-/
include α w R hR π hπ hzero hI in
def boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso (n : ℤ) :
    JD.obj.homology n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj (QC.obj K)) :=
  (hcF n).symm ≪≫ rhF n

/-- **The actual ordinary homology-unit identity.** The literal mapped
total augmentation retains the native cohomology unit on the original
input complex through this original mapped-total homology chart.

Source: derived here.
-/
lemma boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit (n : ℤ) :
    homologyMap (boundedOriginalMappedProductTotalAugmentation F M hneg bound hbelow A hA α w).hom n ≫
        (boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso F M hneg bound hbelow A hA α w
          R hR π hπ hzero hI n).hom = F.rightDerivedPlusCohomologyUnit K n := by
  rw [boundedOriginalMappedProductTotalAugmentation_eq]
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map uC.hom ≫
    (boundedOriginalProductTotalCoefficientIso F M hneg bound hbelow).hom) n ≫
      ((hcF n).inv ≫ (rhF n).hom) = _
  calc
    _ = (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map uC.hom) n ≫
        ((hcF n).hom ≫ (hcF n).inv)) ≫ (rhF n).hom := by
      simp only [homologyMap_comp, Category.assoc]
    _ = homologyMap ((F.mapHomologicalComplex (.up ℤ)).map uC.hom) n ≫ (rhF n).hom := by
      rw [Iso.hom_inv_id, Category.comp_id]
    _ = _ := boundedOriginalProductTotalRightDerivedPlusHomologyIso_unit
      M hneg bound hbelow A hA α w R hR π hπ hzero F hI n

end HomologicalComplex₂
