/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.IntegerProductTailRoos

/-!
# Actual limit and raw LimOne vanishing for arbitrary product tails

The inverse itself needs only Preadditive structure and countable products.
Cokernels suffice for its raw LimOne corollary, and kernels suffice for the
actual inverse-limit cone and its vanishing. No Abelian or exact-product
hypothesis is added to this general tail-family result.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    (A : ℤ → C) (p : ℤ)

local notation "T" => integerProductTailTower A p
local notation "D" => sequentialDifference T

/-- The ORIGINAL arbitrary-family product-tail tower has zero raw LimOne using only cokernels. -/
theorem integerProductTailLimOne_isZero [HasCokernels C] : IsZero (sequentialLimOne T) := by
  change IsZero (cokernel D)
  haveI : IsIso D := by
    change IsIso (integerProductTailDifferenceIso A p).hom
    infer_instance
  exact isZero_cokernel_of_epi D

/-- The actual product-tail inverse limit exists from its native product/difference kernel cone. -/
theorem integerProductTailTower_hasLimit [HasKernels C] : HasLimit T :=
  hasLimit_of_sequential_product_and_kernel T

/-- The ORIGINAL product-tail inverse limit is zero using only kernels and the earned inverse. -/
theorem integerProductTailLimit_isZero [HasKernels C] :
    letI : HasLimit T := integerProductTailTower_hasLimit A p
    IsZero (limit T) := by
  letI : HasLimit T := integerProductTailTower_hasLimit A p
  haveI : IsIso D := by
    change IsIso (integerProductTailDifferenceIso A p).hom
    infer_instance
  have h : IsZero (kernel D) := isZero_kernel_of_mono D
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (sequentialLimitKernelIso T).hom).1
  simp only [Category.id_comp, zero_comp]
  exact h.eq_of_tgt _ _

/-- Every projection of the actual ORIGINAL product-tail limit is its canonical zero map. -/
theorem integerProductTailLimit_π_zero [HasKernels C] (N : ℕ) :
    letI : HasLimit T := integerProductTailTower_hasLimit A p
    limit.π T (op N) = 0 := by
  letI : HasLimit T := integerProductTailTower_hasLimit A p
  exact (integerProductTailLimit_isZero A p).eq_of_src _ _

end CategoryTheory.Limits
