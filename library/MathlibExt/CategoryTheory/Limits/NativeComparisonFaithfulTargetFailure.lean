/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonTargetReflection

/-!
# Actual one-way comparison obstruction under faithful target coefficients

For faithful target E:D→K, monicity of E(Ff) reflects monicity of Ff.
Thus original coefficient failure to preserve a mono persists after E, even
without target mono preservation. On an original mono f this forces the native
kernel comparison after F⋙E non-epi. The dual faithful epi reflection gives
cokernel comparison nonmono on original epi f. These are one-way actual
failure results, strictly weaker in assumptions than full comparison equivalences.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD uK vK

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K : Type uK} [Category.{vK} K] [Abelian K]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (E : D ⥤ K) [E.PreservesZeroMorphisms] [E.Faithful]
  {X Y : C} (f : X ⟶ Y)

/-- **Actual original-mono image failure persists after a faithful target coefficient.**
For original mono f and F(f) nonmono, faithfulness of E reflects Mono
E(Ff) to Mono Ff. Therefore E(Ff) is nonmono, and its actual original
kernel comparison is non-epi by the native zero-kernel criterion. No target
mono preservation, kernel preservation or expected comparison-failure result is assumed.

Source: derived here.
-/
theorem kernelComparison_not_epi_after_faithful_target [Mono f] [HasKernel f]
    (hF : ¬ Mono (F.map f)) : ¬ Epi (kernelComparison f (F ⋙ E)) := by
  apply not_epi_kernelComparison_of_not_mono_map (F ⋙ E) f
  intro h
  letI := h
  exact hF (E.mono_of_mono_map inferInstance)

/-- **Actual original-epi image failure persists after a faithful target coefficient.**
For original epi f and F(f) non-epi, native E faithfulness reflects Epi
E(Ff) to Epi Ff. The actual final coefficient image therefore remains
non-epi and its original cokernel comparison nonmono, without target epi
preservation, expected quotient model or coefficient-exactness premises.

Source: derived here.
-/
theorem cokernelComparison_not_mono_after_faithful_target [Epi f] [HasCokernel f]
    (hF : ¬ Epi (F.map f)) : ¬ Mono (cokernelComparison f (F ⋙ E)) := by
  apply not_mono_cokernelComparison_of_not_epi_map (F ⋙ E) f
  intro h
  letI := h
  exact hF (E.epi_of_epi_map inferInstance)

end CategoryTheory.Limits
