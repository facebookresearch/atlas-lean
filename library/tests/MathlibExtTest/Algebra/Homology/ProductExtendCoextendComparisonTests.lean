/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductCoefficientComparisonIsoCriteria
public import MathlibExtTest.Algebra.Homology.NonflatKernelComparisonNotIsoTests
public import MathlibExtTest.Algebra.Homology.CoextendModTwoCokernelComparisonTests

/-!
# Actual paired extension/coextension coefficients fail different product comparisons

Pair native E=extendScalars(ℤ→ZMod2) and H=coextendScalars(ℤ→ZMod2)
in their actual product target. On the original ×2 map, extension has a
noninvertible kernel comparison; on the original q:ℤ→ZMod2, coextension has
a noninvertible cokernel comparison. The actual product component criterion
therefore detects both product failures without an expected model or arbitrary
coefficient exactness assumption, retaining original source arrows and target maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ProductExtendCoextendComparison

/-- **The actual coefficient pairs extension and coextension in the native product target.**
Use native Functor.prod' of the two actual Mod2 coefficient functors. It
sends original M to(E(M),H(M)) and f to(E(f),H(f)), with no expected
product kernel/cokernel model, finite index or comparison outcome assumed.

Source: derived here.
-/
abbrev P : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2) × ModuleCat.{0} (ZMod 2) :=
  MathlibExtTest.NonflatCokernelComparisonKernelContrast.E.prod'
    MathlibExtTest.CoextendModTwoCokernelComparison.E

section NativeProduct

variable [HasZeroMorphisms (ModuleCat.{0} (ZMod 2) × ModuleCat.{0} (ZMod 2))]
  [P.PreservesZeroMorphisms]

local instance kernel_P_original_two :
    HasKernel (P.map MathlibExtTest.NonflatCokernelComparisonKernelContrast.f) :=
  hasKernel_productArrow (P.map MathlibExtTest.NonflatCokernelComparisonKernelContrast.f)

local instance cokernel_P_original_q :
    HasCokernel (P.map (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)) :=
  hasCokernel_productArrow (P.map (ModuleCat.ofHom
    MathlibExtTest.CoextendModTwoCokernelComparison.q))

/-- **The actual product kernel comparison fails on the original multiplication-by-two map.**
For f=×2, native component comparison criterion would force extension's
kernel comparison invertible if the product comparison were. The actual nonzero
tensor witness contradicts that component property. No expected product kernel
model or arbitrary target exactness is assumed; all original maps are retained.

Source: derived here.
-/
theorem product_kernelComparison_two_not_isIso :
    ¬ IsIso (kernelComparison MathlibExtTest.NonflatCokernelComparisonKernelContrast.f P) := by
  intro h
  have hc := (kernelComparison_product_isIso_iff P
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.f).mp h
  exact MathlibExtTest.NonflatKernelComparisonNotIso.original_kernelComparison_not_isIso hc.1

/-- **The actual product cokernel comparison fails on the original integer-to-Mod2 quotient.**
For q, native product comparison invertibility would force coextension's
cokernel comparison invertible. Its actual missing identity-Hom preimage makes
that comparison nonmono, hence not Iso. This is an original coefficient-map
obstruction rather than an expected product quotient/model result premise.

Source: derived here.
-/
theorem product_cokernelComparison_quotient_not_isIso :
    ¬ IsIso (cokernelComparison
      (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q) P) := by
  intro h
  have hc := (cokernelComparison_product_isIso_iff P
    (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)).mp h
  letI := hc.2
  exact MathlibExtTest.CoextendModTwoCokernelComparison.coextended_q_cokernelComparison_not_mono
    inferInstance

/-- **The same actual product coefficient has distinct original kernel and cokernel failures.**
For paired extension/coextension P, kernel comparison on original×2 and
cokernel comparison on original q both fail invertibility for their specific
genuine component reasons. No global coefficient exactness, expected product
model or supplied comparison-failure outcome is used.

Source: derived here.
-/
theorem paired_product_native_comparison_failures :
    ¬ IsIso (kernelComparison MathlibExtTest.NonflatCokernelComparisonKernelContrast.f P) ∧
      ¬ IsIso (cokernelComparison
        (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q) P) :=
  ⟨product_kernelComparison_two_not_isIso,product_cokernelComparison_quotient_not_isIso⟩

end NativeProduct

end MathlibExtTest.ProductExtendCoextendComparison
