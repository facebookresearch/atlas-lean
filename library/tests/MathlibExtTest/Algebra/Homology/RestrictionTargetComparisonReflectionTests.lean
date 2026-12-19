/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonTargetReflection
public import MathlibExtTest.Algebra.Homology.NonflatKernelComparisonNotIsoTests
public import MathlibExtTest.Algebra.Homology.CoextendModTwoCokernelComparisonTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Actual restriction targets reflect paired nonflat comparison defects

The actual restriction functor U:ModuleCat(ZMod2)→ModuleCat(ℤ) is faithful and
preserves monos/epis because its underlying maps are unchanged. Therefore the
original extendScalars ×2 kernel comparison failure and coextendScalars quotient
cokernel comparison failure persist after U. These are actual target-functor
comparison laws on original source arrows, not expected target models or
blanket exactness claims for the nonflat/coextension coefficients.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.RestrictionTargetComparisonReflection

/-- **The actual target restriction forgets only Mod2 coefficient structure.**
For χ:ℤ→ZMod2, native U=restrictScalars χ has the same carrier maps.
It is the actual faithful target functor used to compare original coefficient
images, not an assumed inverse or quotient-model chart.

Source: derived here.
-/
abbrev χ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

abbrev U : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars χ

/-- **The actual target restriction preserves monicity of original coefficient maps.**
For h mono in ModuleCat ZMod2, original injectivity is unchanged after U.
Native ModuleCat monicity therefore gives U(h) mono, without an expected
comparison or arbitrary kernel-model premise.

Source: derived here.
-/
instance U_preserves_mono : U.PreservesMonomorphisms where
  preserves h := by
    apply (ModuleCat.mono_iff_injective (U.map h)).mpr
    exact (ModuleCat.mono_iff_injective h).mp inferInstance

/-- **The actual target restriction preserves epimorphicity of original coefficient maps.**
For h epi in ModuleCat ZMod2, native surjectivity is unchanged under U.
Its original underlying function therefore remains epi in ModuleCat ℤ, without
assuming any exactness of the source coefficient functor.

Source: derived here.
-/
instance U_preserves_epi : U.PreservesEpimorphisms where
  preserves h := by
    apply (ModuleCat.epi_iff_surjective (U.map h)).mpr
    exact (ModuleCat.epi_iff_surjective h).mp inferInstance

/-- **The actual nonflat extension's kernel comparison failure survives target restriction.**
For original f=×2 and E=extendScalars χ, the native kernel comparison is
not Iso by its actual nonzero tensor witness. Faithful mono-preserving U
reflects the exact original-mono criterion, so the E⋙U comparison remains
noninvertible on the original kernel objects, with no expected target-model assumption.

Source: derived here.
-/
theorem restricted_extend_kernelComparison_not_isIso :
    ¬ IsIso (kernelComparison
      MathlibExtTest.NonflatCokernelComparisonKernelContrast.f
      (MathlibExtTest.NonflatCokernelComparisonKernelContrast.E ⋙ U)) :=
  (not_isIso_kernelComparison_target_faithful_iff
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.E U
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.f).mpr
    MathlibExtTest.NonflatKernelComparisonNotIso.original_kernelComparison_not_isIso

/-- **The actual coextension's cokernel comparison failure survives target restriction.**
For original q:ℤ→ZMod2 and E=coextendScalars χ, actual missing identity-Hom
preimage makes E(q) non-epi and native cokernel κ not Mono, hence not Iso.
Faithful epi-preserving U detects the same original-epi comparison failure after
restriction, with no expected comparison or quotient model premise.

Source: derived here.
-/
theorem restricted_coextend_cokernelComparison_not_isIso :
    ¬ IsIso (cokernelComparison
      (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)
      (MathlibExtTest.CoextendModTwoCokernelComparison.E ⋙ U)) := by
  apply (not_isIso_cokernelComparison_target_faithful_iff
    MathlibExtTest.CoextendModTwoCokernelComparison.E U
    (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)).mpr
  exact not_isIso_cokernelComparison_of_not_epi_map
    MathlibExtTest.CoextendModTwoCokernelComparison.E
    (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)
    MathlibExtTest.CoextendModTwoCokernelComparison.coextended_q_not_epi

end MathlibExtTest.RestrictionTargetComparisonReflection
