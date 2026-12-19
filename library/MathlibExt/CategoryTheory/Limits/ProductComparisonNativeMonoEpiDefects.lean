/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductCoefficientNativeComparisons
public import MathlibExt.CategoryTheory.Limits.ProductArrowMonoEpiCriteria

/-!
# Actual product comparison mono/epi defects are componentwise

For arbitrary original f and a product coefficient F:A→C×D, native
kernel/cokernel comparison maps factor through actual component charts. Product
arrow mono/epi tests and the actual chart isomorphisms therefore identify
comparison mono/epi with the two projected coefficient conditions. This gives
actual comparison-defect criteria without original Mono/Epi, expected kernels,
quotient models or a faithful product projection assumption.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
  [HasZeroMorphisms (C × D)]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms] {X Y : A} (f : X ⟶ Y)

attribute [local instance] prod_fst_preservesZero prod_snd_preservesZero

/-- **Native product kernel comparison monicity is exactly projected component monicity.**
For arbitrary original f, κF followed by the actual native component chart
is the pair of κfstF,κsndF. Native Iso composition and exact product-arrow
criteria identify Mono κF with both Mono component comparisons, without original
mono, expected kernel model or faithful projection hypotheses.

Source: derived here.
-/
theorem kernelComparison_product_mono_iff
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (F.map f).1] [HasKernel (F.map f).2] :
    Mono (kernelComparison f F) ↔
      Mono (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) ∧
        Mono (kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)) := by
  have h := kernelComparison_product_component_factorization F f
  constructor
  · intro hm
    letI := hm
    have hp : Mono (kernelComparison f F ≫ (productArrowKernelIso (F.map f)).hom) := inferInstance
    rw [h] at hp
    exact (mono_product_arrow_iff _).mp hp
  · intro hp
    have hm := (mono_product_arrow_iff _).mpr hp
    have hc : Mono (kernelComparison f F ≫ (productArrowKernelIso (F.map f)).hom) := by rw [h];
      exact hm
    letI := hc
    exact mono_of_mono (kernelComparison f F) (productArrowKernelIso (F.map f)).hom

/-- **Native product cokernel comparison epimorphicity is exactly projected component
  epimorphicity.**
For arbitrary f, κF is the actual component chart followed by the κfstF,κsndF
pair. Native Iso composition and product-arrow epi criterion identify Epi κF
with Epi of both projected comparisons, retaining original quotient direction
without original epi, expected quotient or faithful projection hypotheses.

Source: derived here.
-/
theorem cokernelComparison_product_epi_iff
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (F.map f).1] [HasCokernel (F.map f).2] :
    Epi (cokernelComparison f F) ↔
      Epi (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) ∧
        Epi (cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)) := by
  have h := cokernelComparison_product_component_factorization F f
  constructor
  · intro he
    letI := he
    have hp : Epi ((productArrowCokernelIso (F.map f)).inv ≫ cokernelComparison f F) :=
      inferInstance
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hp
    exact (epi_product_arrow_iff _).mp hp
  · intro hp
    have he := (epi_product_arrow_iff _).mpr hp
    rw [h]
    letI := he
    infer_instance

end CategoryTheory.Limits
