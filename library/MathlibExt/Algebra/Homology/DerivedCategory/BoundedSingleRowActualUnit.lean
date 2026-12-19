/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SingleRowTotalComparison
public import MathlibExt.Algebra.Homology.RowZeroTotalAugmentationToOriginal
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedInjectiveRightDerivedPlusComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalProductTotalUnit

/-!
# The original single-row total and its bounded derived unit

For an original chain complex $A$ in $C^{\mathrm{op}}$, the native resolution-row
single double complex has total isomorphic to $A$. Its original augmentation is
the same forward comparison. Applying unop gives the actual cochain augmentation
from $K=A^{\mathrm{unop}}$ to the original total model. A lower bound on $A$ supplies
both bounded objects, and injective terms in $K$ supply injective total terms.
The existing bounded model comparison then identifies this original augmentation
with the native unit for every additive coefficient functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable (A : ChainComplex Cᵒᵖ ℤ) (bound : ℤ)
  (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))

local notation "M" => singleRow (.down ℤ) A
local notation "α" => (HomologicalComplex.singleObjXSelf (.down ℤ) 0 A).hom
local notation "K" => boundedOriginalProductTotalInputPlus bound A hA

/-- **Native unop comparison for the original total.** For the original $A$,
map the existing single-row total isomorphism through the native unop functor.
The result has source the actual total unop and target $A^{\mathrm{unop}}$.

Source: derived here. -/
def originalSingleRowUnopIso :
    letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
    (M.total (.down ℤ)).unop ≅ A.unop := by
  letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  exact (HomologicalComplex.unopFunctor C (.down ℤ)).mapIso
    (singleRowTotalIso (.down ℤ) A).symm.op

/-- **Bounded original single-row total.** The original input bound also bounds
its actual single-row total unop, via the already computed native comparison.
No total or model comparison is supplied as a hypothesis.

Source: derived here. -/
def originalSingleRowTotalPlus : CochainComplex.Plus C := by
  letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  have hs : (M.total (.down ℤ)).unop.IsStrictlyGE bound := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact ((hA i hi).unop).of_iso (HomologicalComplex.Hom.isoApp (originalSingleRowUnopIso A) i)
  exact ⟨(M.total (.down ℤ)).unop, ⟨bound, hs⟩⟩

/-- **Computed bounded comparison to the original input.** The bounded total
and bounded cochain input retain the actual native single-row isomorphism on
their underlying complexes.

Source: derived here. -/
def originalSingleRowTotalPlusIso : originalSingleRowTotalPlus A bound hA ≅ K := by
  letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  exact ObjectProperty.isoMk _ (originalSingleRowUnopIso A)

/-- **The original row augmentation.** The zero-row complex is the native
single complex; its augmentation to $A$ is the native degree-zero evaluation
isomorphism, and its preceding differential is zero.

Source: derived here. -/
def originalSingleRowAugmentationZero : M.flip.d 1 0 ≫ α = 0 := by
  simp only [singleRow, flip_flip, HomologicalComplex.single_obj_d, zero_comp]

/-- **The original augmentation is the native total comparison.** The actual
row-zero augmentation of the single-row double complex agrees with the existing
native total isomorphism. Equality is checked through the actual original
resolution-zero summand reader.

Source: derived here. -/
lemma rowZeroTotalAugmentationToOriginal_singleRow :
    letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
    rowZeroTotalAugmentationToOriginal M A α (originalSingleRowAugmentationZero A) =
      (singleRowTotalIso (.down ℤ) A).hom := by
  letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  ext n
  let e := singleRowTotalIso (.down ℤ) A
  letI : IsIso (e.inv.f n) := (HomologicalComplex.Hom.isoApp e n).isIso_inv
  apply (cancel_epi (e.inv.f n)).1
  change (singleRowTotalIso (.down ℤ) A).inv.f n ≫ _ =
    (singleRowTotalIso (.down ℤ) A).inv.f n ≫ _
  simp only [singleRowTotalIso_inv_f, Category.assoc,
    ι_rowZeroTotalAugmentationToOriginal, ι_singleRowTotalIso_hom]

/-- **The actual bounded cochain augmentation.** Map the original row-zero
augmentation through the native unop functor. The source is the original bounded
cochain $K$, and the target is the actual original single-row total.

Source: derived here. -/
def originalSingleRowAugmentation : K ⟶ originalSingleRowTotalPlus A bound hA := by
  letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  exact ⟨(HomologicalComplex.unopFunctor C (.down ℤ)).map
    (rowZeroTotalAugmentationToOriginal M A α (originalSingleRowAugmentationZero A)).op⟩

/-- **The augmentation is the computed inverse.** The original cochain
augmentation is the inverse of the native bounded total comparison, with no
replacement map or expected-isomorphism assumption.

Source: derived here. -/
lemma originalSingleRowAugmentation_eq_inv :
    originalSingleRowAugmentation A bound hA = (originalSingleRowTotalPlusIso A bound hA).inv := by
  letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  apply ObjectProperty.hom_ext
  change (HomologicalComplex.unopFunctor C (.down ℤ)).map
    (rowZeroTotalAugmentationToOriginal M A α (originalSingleRowAugmentationZero A)).op = _
  rw [rowZeroTotalAugmentationToOriginal_singleRow]
  rfl

/-- **Earned quasi-isomorphism of the original augmentation.** The original
augmentation is an isomorphism, hence a quasi-isomorphism, because its inverse
was computed from the actual original total.

Source: derived here. -/
instance originalSingleRowAugmentation_isIso : IsIso (originalSingleRowAugmentation A bound hA) := by
  rw [originalSingleRowAugmentation_eq_inv]
  infer_instance

variable (hI : ∀ i : ℤ, Injective (A.unop.X i))

/-- **Injective actual total terms.** When the original bounded cochain has
injective terms, the original total does too. The computed component
isomorphism transports each given original injective object.

Source: derived here. -/
lemma originalSingleRowTotalPlus_injective (i : ℤ) :
    Injective ((originalSingleRowTotalPlus A bound hA).obj.X i) := by
  letI : M.HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  exact Injective.of_iso (HomologicalComplex.Hom.isoApp (originalSingleRowUnopIso A) i).symm (hI i)

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [EnoughInjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual single-row total computes the native bounded derived functor.**
The original cochain bound, injective terms and computed augmentation supply
all inputs to the existing native bounded model comparison for any additive
$F$. Neither exactness of $F$ nor an output model isomorphism is assumed.

Source: derived here. -/
def originalSingleRowRightDerivedPlusIso :
    DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj
      (originalSingleRowTotalPlus A bound hA)) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) := by
  letI : ∀ i : ℤ, Injective ((originalSingleRowTotalPlus A bound hA).obj.X i) :=
    originalSingleRowTotalPlus_injective A bound hA hI
  exact F.boundedInjectiveModelDerivedPlusIso (originalSingleRowAugmentation A bound hA)

/-- **The same original single-row unit.** The actual original augmentation,
followed by the computed derived comparison, is the native bounded right-derived
unit on the original cochain $K$.

Source: derived here. -/
lemma originalSingleRowRightDerivedPlusIso_unit :
    DerivedCategory.Plus.Q.map
        (F.mapCochainComplexPlus.map (originalSingleRowAugmentation A bound hA)) ≫
      (originalSingleRowRightDerivedPlusIso A bound hA hI F).hom =
        F.rightDerivedFunctorPlusUnit.app K := by
  letI : ∀ i : ℤ, Injective ((originalSingleRowTotalPlus A bound hA).obj.X i) :=
    originalSingleRowTotalPlus_injective A bound hA hI
  exact F.boundedInjectiveModelDerivedPlusIso_unit (originalSingleRowAugmentation A bound hA)

end HomologicalComplex₂
