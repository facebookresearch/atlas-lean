/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductKernelComparisonDefectIso

/-!
# Actual native cokernel-defect isomorphism for product coefficient comparisons

For arbitrary original f and product coefficient F, native κF equals the
actual component source chart followed by(κfstF,κsndF). Native cokernel.mapIso
with source chart and identity target identifies coker κF with the original
pair-comparison cokernel, then the actual component chart identifies its two
projected cokernel defects. The opposite κ direction is retained, with no
expected defect model or coefficient exactness outcome premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

attribute [local instance] prod_fst_preservesZero prod_snd_preservesZero

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms] {X Y : A} (f : X ⟶ Y)
  [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (F.map f).1] [HasCokernel (F.map f).2]
  [HasCokernel (cokernelComparison f F)]
  [HasCokernel (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D))]
  [HasCokernel (cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))]

/-- **The actual product comparison cokernel is the pair of projected comparison cokernels.**
For f,F and actual native cokernels, κF=chart;(κfstF,κsndF) gives the
original comparison square with source chart Iso and target identity. Native
cokernel.mapIso and the actual component cokernel chart construct the defect
Iso without an expected model, comparison inverse or preservation premise.

Source: derived here.
-/
def productCokernelComparisonDefectIso :
    cokernel (cokernelComparison f F) ≅
      (cokernel (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)),
        cokernel (cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))) := by
  let pair : (cokernel (F.map f).1,cokernel (F.map f).2) ⟶ F.obj (cokernel f) :=
    (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D),
      cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))
  letI : HasCokernel pair := hasCokernel_productArrow pair
  let h : cokernelComparison f F ≫ (Iso.refl (F.obj (cokernel f))).hom =
      (productArrowCokernelIso (F.map f)).hom ≫ pair := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      cokernelComparison_product_component_factorization F f
  exact (cokernel.mapIso (cokernelComparison f F) pair
    (productArrowCokernelIso (F.map f)) (Iso.refl _) h) ≪≫ productArrowCokernelIso pair

/-- **The native product cokernel defect chart has the actual original projection characteristic.**
Native cokernel.π κF followed by the earned defect chart equals the pair
of original projected comparison-cokernel projections. Native mapIso projection
and component chart characteristics prove the equality, retaining original κ
objects and direction with no expected defect-reader model assumed.

Source: derived here.
-/
theorem productCokernelComparisonDefectIso_π_hom :
    cokernel.π (cokernelComparison f F) ≫ (productCokernelComparisonDefectIso F f).hom =
      ((cokernel.π (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)),
        cokernel.π (cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))) :
          F.obj (cokernel f) ⟶
          (cokernel (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)),
            cokernel (cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)))) := by
  dsimp [productCokernelComparisonDefectIso]
  simp only [Iso.trans_hom, Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    productArrowCokernelIso_π_hom, Category.id_comp]

end CategoryTheory.Limits
