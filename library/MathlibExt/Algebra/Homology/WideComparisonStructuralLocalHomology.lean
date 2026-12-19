/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Specific original diagrams earn native local homology preservation

For the kernel row, preserve its original product-lift kernel and the
cokernel of the actual wide comparison. For the quotient row, preserve
the original coproduct-desc cokernel and the kernel of the actual wide
comparison. Native chosen homology data and its mk' theorem earn local
preservation from these exact diagrams, without global exactness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD uE vE

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  (H : D ⥤ E) [Functor.PreservesZeroMorphisms H]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [PreservesLimit (parallelPair (Pi.lift (fun i => F.map (f i))) 0) H]
  [PreservesColimit (parallelPair (wideJointKernelComparison F f K) 0) H]

/-- The two original kernel-row diagrams earn its native preserved-left-homology condition. -/
theorem wideKernelComparisonRow_preservesLeftHomologyOf :
    H.PreservesLeftHomologyOf (wideKernelComparisonRow F f K) := by
  let h := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow F f K)
  letI : h.IsPreservedBy H :=
    { g := by change PreservesLimit (parallelPair (Pi.lift (fun i => F.map (f i))) 0) H
              infer_instance
      f' := by change PreservesColimit (parallelPair (wideJointKernelComparison F f K) 0) H
               infer_instance }
  exact Functor.PreservesLeftHomologyOf.mk' H h

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [PreservesColimit (parallelPair (Sigma.desc (fun i => F.map (f i))) 0) H]
  [PreservesLimit (parallelPair (wideJointCokernelComparison F f Q) 0) H]

/-- The two original quotient-row diagrams earn its native preserved-right-homology condition. -/
theorem wideCokernelComparisonRow_preservesRightHomologyOf :
    H.PreservesRightHomologyOf (wideCokernelComparisonRow F f Q) := by
  let h := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow F f Q)
  letI : h.IsPreservedBy H :=
    { f := by change PreservesColimit (parallelPair (Sigma.desc (fun i => F.map (f i))) 0) H
              infer_instance
      g' := by change PreservesLimit (parallelPair (wideJointCokernelComparison F f Q) 0) H
               infer_instance }
  exact Functor.PreservesRightHomologyOf.mk' H h

end Cokernel

end CategoryTheory.Limits.JointEquations
