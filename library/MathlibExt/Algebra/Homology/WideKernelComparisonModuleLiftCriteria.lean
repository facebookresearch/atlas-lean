/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonHomologyDefect
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original module preimages detect actual finite-family homology obstructions

The native homology obstruction of an original target joint-kernel class
vanishes exactly when that class has an actual original mapped wide-kernel
preimage. Native module cokernel charts and the canonical homology chart
prove the criterion, without a global coefficient-surjectivity premise.
The ring, carrier and source-category worlds remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uR vM

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {R : Type uR} [Ring R]
  (F : C ⥤ ModuleCat.{vM} R) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [(wideKernelComparisonRow F f K).HasHomology]

/-- Individual original homology obstruction classes retain their actual native cokernel zero
locus. -/
theorem wideKernelComparisonObstruction_apply_zero_iff
    (y : kernel (Pi.lift (fun i => F.map (f i)))) :
    wideKernelComparisonObstruction F f K y = 0 ↔
      cokernel.π (wideJointKernelComparison F f K) y = 0 := by
  let e := (wideKernelComparisonRow F f K).homologyIsoCokernelLift
  have hi : Function.Injective e.inv :=
    (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  constructor
  · intro h
    apply hi
    simpa only [map_zero, wideKernelComparisonObstruction] using h
  · intro h
    change e.inv (cokernel.π (wideJointKernelComparison F f K) y) = 0
    rw [h, map_zero]

/-- The actual native comparison-cokernel projection vanishes precisely on its original linear
range. -/
theorem wideKernelComparison_cokernel_apply_zero_iff
    (y : kernel (Pi.lift (fun i => F.map (f i)))) :
    cokernel.π (wideJointKernelComparison F f K) y = 0 ↔
      y ∈ (wideJointKernelComparison F f K).hom.range := by
  let a := wideJointKernelComparison F f K
  let e := ModuleCat.cokernelIsoRangeQuotient a
  have h := congrArg (fun m => m y) (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom a)
  change e.hom (cokernel.π a y) = a.hom.range.mkQ y at h
  constructor
  · intro hz
    apply Submodule.Quotient.mk_eq_zero.mp
    exact h.symm.trans (by rw [hz, map_zero])
  · intro hz
    apply e.toLinearEquiv.injective
    simpa only [map_zero] using h.trans (Submodule.Quotient.mk_eq_zero.mpr hz)

/-- Actual original target-kernel classes have zero homology obstruction exactly at original
preimages. -/
theorem wideKernelComparisonObstruction_apply_zero_iff_original_lift
    (y : kernel (Pi.lift (fun i => F.map (f i)))) :
    wideKernelComparisonObstruction F f K y = 0 ↔
      ∃ x : F.obj (wideJointKernel f K), wideJointKernelComparison F f K x = y :=
  (wideKernelComparisonObstruction_apply_zero_iff F f K y).trans
    (wideKernelComparison_cokernel_apply_zero_iff F f K y)

/-- An original target-kernel class with no mapped wide-kernel preimage has genuine nonzero
homology. -/
theorem wideKernelComparisonObstruction_nonzero_of_no_original_lift
    (y : kernel (Pi.lift (fun i => F.map (f i))))
    (hy : ¬ ∃ x : F.obj (wideJointKernel f K), wideJointKernelComparison F f K x = y) :
    wideKernelComparisonObstruction F f K y ≠ 0 := by
  intro h
  exact hy ((wideKernelComparisonObstruction_apply_zero_iff_original_lift F f K y).mp h)

end CategoryTheory.Limits.JointEquations

