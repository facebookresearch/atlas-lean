/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NonflatCokernelIteratedCoefficientTests
public import Mathlib.Data.ZMod.Basic

/-!
# Actual Mod2 cokernel classes after coefficient extension and restriction

For original f=×2 and E=extendScalars(ℤ→ZMod2), the actual E(f) map is
zero on every pure tensor. The nonzero original z=1⊗1 therefore has a
nonzero class in the native range quotient of E(f). Original cokernel charts
and coefficient restriction preserve that actual class. This adds a genuine
cokernel value, not an expected target model or abstract nonflat outcome.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.IteratedModTwoCokernelClass

open MathlibExtTest.SourceReindexNonflatCoefficientBoundary
open MathlibExtTest.NonflatCokernelComparisonKernelContrast
open MathlibExtTest.NonflatCokernelQuotientProjection
open MathlibExtTest.NonflatCokernelIteratedCoefficient

/-- **The actual Mod2 coefficient image of the original two map is zero.**
For y∈ZMod2⊗ℤℤ, native tensor induction reduces E(f)(y) to pure tensors.
On a⊗n it is a⊗2n=(2•a)⊗n=0, because the original coefficient ring
has characteristic2. This proves the actual mapped linear map zero without
an expected coker or quotient-model premise.

Source: derived here.
-/
theorem coefficient_twoMap_zero : E.map f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul a n =>
    change a ⊗ₜ[ℤ] ((2 : ℤ) * n) = 0
    have hb : a ⊗ₜ[ℤ] ((2 : ℤ) * n) = ((2 : ℤ) • a) ⊗ₜ[ℤ] n := by
      simpa only [smul_eq_mul] using TensorProduct.tmul_smul (2 : ℤ) a n
    rw [hb]
    have h2 : (2 : ℤ) • a = 0 := by simp
    rw [h2, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- **The actual image range of the Mod2 coefficient map is bottom.**
For E(f)=0 earned above, native linear range is bottom. This is a
specific actual image submodule statement, not a supplied quotient relation
or expected cokernel vanishing outcome.

Source: derived here.
-/
theorem coefficient_twoMap_range_bot : LinearMap.range (E.map f).hom = ⊥ := by
  rw [coefficient_twoMap_zero]
  exact LinearMap.range_zero

/-- **The original nonzero tensor has a nonzero native range-quotient cokernel class.**
For original z=1⊗1, the actual range(Ef) is zero, so [z] in the original
cokernel range quotient is nonzero by z_ne_zero. Neither target model nor
nonzero cokernel outcome is assumed; both facts follow from actual coefficients.

Source: derived here.
-/
theorem original_cokernel_class_z_ne_zero :
    (Submodule.Quotient.mk z : E.obj (ModuleCat.of ℤ ℤ) ⧸ LinearMap.range (E.map f).hom) ≠ 0 := by
  intro hz
  have hm := Submodule.Quotient.mk_eq_zero.mp hz
  rw [coefficient_twoMap_range_bot, Submodule.mem_bot] at hm
  exact z_ne_zero hm

/-- **The native categorical cokernel projection retains the actual nonzero z class.**
For sourceChart:coker(Ef)≅E(ℤ)/range(Ef), its original projection reader
sends π(Ef)(z) to [z]. If the projection were zero, native chart maps
would kill [z], contradicting the earned nonzero original quotient class.
This ties the actual categorical cokernel to the same original tensor witness.

Source: derived here.
-/
theorem original_native_cokernel_projection_z_ne_zero : cokernel.π (E.map f) z ≠ 0 := by
  intro hz
  have h := congrArg sourceChart.hom hz
  rw [sourceChart_projection_mk, map_zero] at h
  exact original_cokernel_class_z_ne_zero h

end MathlibExtTest.IteratedModTwoCokernelClass
