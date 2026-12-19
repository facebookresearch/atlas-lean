/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductCoefficientNativeComparisons

/-!
# Arbitrary-arrow native comparison isomorphism criteria for product coefficients

For any original arrow f and actual product coefficient F:A→C×D, native
kernel and cokernel component charts factor its comparisons into the two
projected coefficient comparisons. Native product IsIso and the earned charts
therefore characterize invertibility componentwise, without original Mono/Epi,
expected models or assumed preservation. This strictly extends the original-arrow
mono/epi dropped-map criterion to arbitrary kernel/cokernel comparison objects.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms]
  {X Y : A} (f : X ⟶ Y)

attribute [local instance] prod_fst_preservesZero prod_snd_preservesZero

/-- **Native product kernel comparison is invertible exactly when both projected comparisons are.**
For arbitrary original f and its actual component kernels, κF followed by
the earned component chart is the pair of κfstF,κsndF. Composition with
an actual Iso preserves/refects IsIso, and native isIso_prod_iff gives the
component criterion without original mono or expected comparison model hypotheses.

Source: derived here.
-/
theorem kernelComparison_product_isIso_iff
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (F.map f).1] [HasKernel (F.map f).2] :
    IsIso (kernelComparison f F) ↔
      IsIso (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) ∧
        IsIso (kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)) := by
  have h := kernelComparison_product_component_factorization F f
  constructor
  · intro hi
    letI := hi
    have hp : IsIso ((kernelComparison f F) ≫ (productArrowKernelIso (F.map f)).hom) :=
      inferInstance
    rw [h] at hp
    exact isIso_prod_iff.mp hp
  · intro hp
    have hi := isIso_prod_iff.mpr hp
    have he : kernelComparison f F =
        ((kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D),
          kernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)) :
            F.obj (kernel f) ⟶ (kernel (F.map f).1,kernel (F.map f).2)) ≫
          (productArrowKernelIso (F.map f)).inv := by
      apply (cancel_mono (productArrowKernelIso (F.map f)).hom).mp
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
    rw [he]
    letI := hi
    infer_instance

/-- **Native product cokernel comparison is invertible exactly when both projected comparisons
  are.**
For arbitrary f, κF is the earned component chart followed by the native
pair κfstF,κsndF. Its actual chart Iso and native product isomorphism
criterion identify invertibility with both projected native comparisons, without
original epi, preservation or expected quotient-model hypotheses.

Source: derived here.
-/
theorem cokernelComparison_product_isIso_iff
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (F.map f).1] [HasCokernel (F.map f).2] :
    IsIso (cokernelComparison f F) ↔
      IsIso (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) ∧
        IsIso (cokernelComparison f (F ⋙ CategoryTheory.Prod.snd C D)) := by
  have h := cokernelComparison_product_component_factorization F f
  constructor
  · intro hi
    letI := hi
    have hp : IsIso ((productArrowCokernelIso (F.map f)).inv ≫ cokernelComparison f F) :=
      inferInstance
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hp
    exact isIso_prod_iff.mp hp
  · intro hp
    have hi := isIso_prod_iff.mpr hp
    rw [h]
    letI := hi
    infer_instance

end CategoryTheory.Limits
