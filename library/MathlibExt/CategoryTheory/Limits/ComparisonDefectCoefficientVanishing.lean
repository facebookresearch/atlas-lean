/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ComparisonDefectCoefficientRetracts

/-!
# Invariance of actual comparison-defect vanishing under coefficient isomorphisms

An actual natural coefficient isomorphism e:F≅G gives structural retracts
in both directions. The preceding defect-retract laws therefore make
vanishing of the actual kernel and cokernel comparison defects invariant.
This uses the original comparison arrows; it requires no exact coefficient
functor or transported expected defect model.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (e : F ≅ G) {X Y : C} (f : X ⟶ Y)

/-- **Natural coefficient isomorphisms preserve and reflect vanishing of actual kernel defects.**
For e:F≅G and original f with actual comparison kernels, kerκF is a zero
object exactly when kerκG is. Each implication uses one structural
coefficient retract e.hom,e.inv, so no kernel-preservation conclusion is
smuggled into the hypotheses.

Source: derived here.
-/
theorem kernelComparisonDefect_isZero_iff_of_coefficient_iso
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)] :
    IsZero (kernel (kernelComparison f F)) ↔ IsZero (kernel (kernelComparison f G)) := by
  constructor
  · exact kernelComparisonDefect_isZero_of_coefficient_retract G F e.inv e.hom
      e.inv_hom_id f
  · exact kernelComparisonDefect_isZero_of_coefficient_retract F G e.hom e.inv
      e.hom_inv_id f

/-- **Natural coefficient isomorphisms preserve and reflect vanishing of actual cokernel defects.**
For e:F≅G and f, cokerκF is a zero object exactly when cokerκG is.
The opposite cokernel comparison direction still produces the same two
structural retracts, and both implications use their actual split identities.

Source: derived here.
-/
theorem cokernelComparisonDefect_isZero_iff_of_coefficient_iso
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)] :
    IsZero (cokernel (cokernelComparison f F)) ↔ IsZero (cokernel (cokernelComparison f G)) := by
  constructor
  · exact cokernelComparisonDefect_isZero_of_coefficient_retract G F e.inv e.hom
      e.inv_hom_id f
  · exact cokernelComparisonDefect_isZero_of_coefficient_retract F G e.hom e.inv
      e.hom_inv_id f

end CategoryTheory.Limits
