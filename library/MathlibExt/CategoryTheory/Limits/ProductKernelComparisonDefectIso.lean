/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductComparisonNativeMonoEpiDefects

/-!
# Actual native kernel-defect isomorphism for product coefficient comparisons

For arbitrary original f and product coefficient F, the native comparison κF
postcomposed with its actual component chart equals the pair of projected κ
maps. Native kernel.mapIso with identity on the original source and that chart
identifies ker κF with the pair-comparison kernel; the actual product kernel
chart then gives(ker κfstF,ker κsndF). This is an earned actual defect Iso,
not an expected comparison model or assumed coefficient exactness outcome.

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
  [HasKernel f] [HasKernel (F.map f)] [HasKernel (F.map f).1] [HasKernel (F.map f).2]
  [HasKernel (kernelComparison f F)]
  [HasKernel (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D))]
  [HasKernel (kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))]


/-- **The actual product comparison kernel is the pair of projected comparison kernels.**
For original f,F and indicated native kernels, the comparison factorization
κF;chart=(κfstF,κsndF) is an actual square with identity source and target
chart Iso. Native kernel.mapIso and the earned component kernel chart therefore
construct the defect Iso without ExpectedIso or coefficient preservation premises.

Source: derived here.
-/
def productKernelComparisonDefectIso :
    kernel (kernelComparison f F) ≅
      (kernel (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)),
        kernel (kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))) := by
  let pair : F.obj (kernel f) ⟶ (kernel (F.map f).1,kernel (F.map f).2) :=
    (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D),
      kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))
  letI : HasKernel pair := hasKernel_productArrow pair
  let h : kernelComparison f F ≫ (productArrowKernelIso (F.map f)).hom =
      (Iso.refl (F.obj (kernel f))).hom ≫ pair := by
    simpa only [Iso.refl_hom, Category.id_comp] using
      kernelComparison_product_component_factorization F f
  exact (kernel.mapIso (kernelComparison f F) pair (Iso.refl _) (productArrowKernelIso (F.map f))
    h) ≪≫
    productArrowKernelIso pair

/-- **The native product comparison defect chart keeps the actual original inclusion.**
Its first stage kernel.mapIso has source identity, so native kernel-map
characteristic identifies the original comparison-kernel inclusion with the
component-pair inclusion. The actual component chart retains the projected
comparison-kernel maps; no expected defect reader or model equality is assumed.

Source: derived here.
-/
theorem productKernelComparisonDefectIso_hom_ι :
    (productKernelComparisonDefectIso F f).hom ≫
      ((kernel.ι (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)),
        kernel.ι (kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))) :
          (kernel (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)),
            kernel (kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D))) ⟶ F.obj (kernel f)) =
      kernel.ι (kernelComparison f F) := by
  dsimp [productKernelComparisonDefectIso]
  simp only [Iso.trans_hom, Category.assoc, productArrowKernelIso_hom_ι,
    kernel.map, kernel.lift_ι, Category.comp_id]

end CategoryTheory.Limits
