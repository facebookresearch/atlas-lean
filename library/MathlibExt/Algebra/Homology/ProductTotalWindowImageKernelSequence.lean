/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalWindowCycleImageTower
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! # The original window-homology and leading-image kernel sequence -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- The actual lift kernel, finite-window homology and leading image form a short
complex of inverse diagrams, with their original native natural transformations. -/
def productTotalWindowImageKernelSequence (p : ℕ) (n : ℤ) :
    ShortComplex (OrderDual ℕ ⥤ C) :=
  ShortComplex.mk (productTotalWindowImageLiftKernelInclusion M hneg p n)
    (productTotalWindowImageProjection M hneg p n)
    (productTotalWindowImageLiftKernelInclusion_projection M hneg p n)

/-- The original pointwise kernel fork is limiting in the actual inverse-diagram category. -/
def productTotalWindowImageKernelSequence_isLimit (p : ℕ) (n : ℤ) :
    IsLimit (KernelFork.ofι (productTotalWindowImageKernelSequence M hneg p n).f
      (productTotalWindowImageKernelSequence M hneg p n).zero) := by
  apply evaluationJointlyReflectsLimits
  intro r
  change IsLimit (KernelFork.ofι
    (kernel.ι ((productTotalWindowImageProjection M hneg p n).app r))
    (kernel.condition ((productTotalWindowImageProjection M hneg p n).app r)))
  exact kernelIsKernel _

/-- The actual kernel/window/image sequence is short exact as an inverse diagram. -/
theorem productTotalWindowImageKernelSequence_shortExact (p : ℕ) (n : ℤ) :
    (productTotalWindowImageKernelSequence M hneg p n).ShortExact := by
  letI : ∀ r, Mono ((productTotalWindowImageLiftKernelInclusion M hneg p n).app r) :=
    fun r => by
      change Mono (kernel.ι ((productTotalWindowImageProjection M hneg p n).app r))
      infer_instance
  letI : ∀ r, Epi ((productTotalWindowImageProjection M hneg p n).app r) :=
    fun r => productTotalWindowImageProjection_epi M hneg p n r
  exact
    { exact := ShortComplex.exact_of_f_is_kernel
        (productTotalWindowImageKernelSequence_isLimit M hneg p n)
      mono_f := NatTrans.mono_of_mono_app _
      epi_g := NatTrans.epi_of_epi_app _ }

end HomologicalComplex₂
