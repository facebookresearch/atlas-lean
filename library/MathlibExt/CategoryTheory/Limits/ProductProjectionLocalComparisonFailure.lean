/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductProjectionLocalZeroReflection

/-!
# Actual local product projection detects original coefficient comparison failure

For F:A→C×D and original mono f:X→Y, if the second component of F(X)
is zero, the first projection is locally injective on incoming arrows.
Native original-mono comparison failure of F therefore persists after projection,
although projection need not be globally faithful. The dual uses zero D-component
of F(Y) and an original epi. No expected comparison model or global faithful
projection assumption is introduced.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [Abelian (C × D)] [(CategoryTheory.Prod.fst C D).PreservesZeroMorphisms]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms]
  {X Y : A} (f : X ⟶ Y)

/-- **The actual product projection preserves original-mono kernel failure locally.**
For f mono and F(f) nonmono, IsZero(F(X).2) earns the needed local
Hom-map injectivity of first projection. The native original-mono criterion then
forces κ_(F⋙fst) non-epi. No global projection faithfulness or expected
kernel-model failure is assumed, and the original coefficient maps are retained.

Source: derived here.
-/
theorem kernelComparison_not_epi_after_prod_fst_of_local_zero [Mono f] [HasKernel f]
    (hX : IsZero (F.obj X).2) (hF : ¬ Mono (F.map f)) :
    ¬ Epi (kernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) :=
  kernelComparison_not_epi_of_local_target_injective F (CategoryTheory.Prod.fst C D) f
    (prod_fst_maps_into_injective_of_isZero_snd hX) hF

/-- **The actual product projection preserves original-epi cokernel failure locally.**
For f epi and F(f) non-epi, IsZero(F(Y).2) makes first projection
injective on original outgoing Hom maps. Native local target reflection gives
κ_(F⋙fst) nonmono without global faithfulness, target exactness or a supplied
comparison failure outcome, retaining original cokernel direction.

Source: derived here.
-/
theorem cokernelComparison_not_mono_after_prod_fst_of_local_zero [Epi f] [HasCokernel f]
    (hY : IsZero (F.obj Y).2) (hF : ¬ Epi (F.map f)) :
    ¬ Mono (cokernelComparison f (F ⋙ CategoryTheory.Prod.fst C D)) :=
  cokernelComparison_not_mono_of_local_target_injective F (CategoryTheory.Prod.fst C D) f
    (prod_fst_maps_out_injective_of_isZero_snd hY) hF

end CategoryTheory.Limits
