/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyDetection
public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows

/-!
# Native pointwise detection for original diagram-valued wide comparison rows

The actual wide-kernel or wide-quotient comparison row may take values
in any abelian functor category. Native exact evaluation detects its
original homology and exactness. These are the evaluated original rows,
with their actual mapped terms; no product identification or desired
comparison isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uJ vJ uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ J ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]

/-- Actual original diagram-valued kernel-row exactness is detected by native evaluation. -/
theorem wideKernelComparisonRow_exact_iff_evaluations :
    (wideKernelComparisonRow F f K).Exact ↔
      ∀ j : J, ((wideKernelComparisonRow F f K).map ((evaluation J D).obj j)).Exact :=
  ShortComplex.exact_iff_evaluations _

/-- Actual original diagram-valued kernel-row homology vanishes exactly at every evaluation. -/
theorem wideKernelComparisonRow_homology_isZero_iff_evaluations :
    IsZero (wideKernelComparisonRow F f K).homology ↔
      ∀ j : J, IsZero
        ((wideKernelComparisonRow F f K).map ((evaluation J D).obj j)).homology :=
  ShortComplex.isZero_homology_iff_evaluations _

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]

/-- Native evaluation detects exactness of the actual original diagram-valued quotient row. -/
theorem wideCokernelComparisonRow_exact_iff_evaluations :
    (wideCokernelComparisonRow F f Q).Exact ↔
      ∀ j : J, ((wideCokernelComparisonRow F f Q).map ((evaluation J D).obj j)).Exact :=
  ShortComplex.exact_iff_evaluations _

/-- Actual diagram-valued quotient-row homology is zero exactly at every native evaluation. -/
theorem wideCokernelComparisonRow_homology_isZero_iff_evaluations :
    IsZero (wideCokernelComparisonRow F f Q).homology ↔
      ∀ j : J, IsZero
        ((wideCokernelComparisonRow F f Q).map ((evaluation J D).obj j)).homology :=
  ShortComplex.isZero_homology_iff_evaluations _

end Cokernel

end CategoryTheory.Limits.JointEquations
