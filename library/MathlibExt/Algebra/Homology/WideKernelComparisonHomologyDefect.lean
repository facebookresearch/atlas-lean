/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonExactness
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# The actual kernel-comparison obstruction is native row homology

The cokernel of the actual family comparison is the canonical native
homology of its original comparison row. The native homology isomorphism
gives an actual obstruction projection from the target joint kernel.
Its zero condition retains the original cokernel projection exactly.

Only native homology and cokernel constructors are reused.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [(wideKernelComparisonRow F f K).HasHomology]

/-- The actual comparison defect is its original native cokernel object. -/
abbrev wideKernelComparisonDefect : D := cokernel (wideJointKernelComparison F f K)

/-- Native row homology gives the actual original target-kernel obstruction projection. -/
def wideKernelComparisonObstruction :
    kernel (Pi.lift (fun i => F.map (f i))) ⟶ (wideKernelComparisonRow F f K).homology :=
  cokernel.π (wideJointKernelComparison F f K) ≫
    (wideKernelComparisonRow F f K).homologyIsoCokernelLift.inv

/-- The actual obstruction retains its original native quotient representative. -/
@[reassoc (attr := simp)]
theorem wideKernelComparisonObstruction_native_projection :
    wideKernelComparisonObstruction F f K ≫
      (wideKernelComparisonRow F f K).homologyIsoCokernelLift.hom =
        cokernel.π (wideJointKernelComparison F f K) := by
  rw [wideKernelComparisonObstruction, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual original family comparison is killed by its native homology obstruction. -/
@[reassoc (attr := simp)]
theorem wideKernelComparison_comp_obstruction :
    wideJointKernelComparison F f K ≫ wideKernelComparisonObstruction F f K = 0 := by
  rw [wideKernelComparisonObstruction, ← Category.assoc, cokernel.condition, zero_comp]

/-- The native homology obstruction is epic by actual quotient universality. -/
theorem wideKernelComparisonObstruction_epi : Epi (wideKernelComparisonObstruction F f K) := by
  dsimp only [wideKernelComparisonObstruction]
  infer_instance

/-- Individual original obstruction values vanish exactly at the actual native cokernel
projection. -/
theorem wideKernelComparisonObstruction_zero_iff {P : D}
    (a : P ⟶ kernel (Pi.lift (fun i => F.map (f i)))) :
    a ≫ wideKernelComparisonObstruction F f K = 0 ↔
      a ≫ cokernel.π (wideJointKernelComparison F f K) = 0 := by
  constructor
  · intro h
    apply (cancel_mono (wideKernelComparisonRow F f K).homologyIsoCokernelLift.inv).mp
    simpa only [Category.assoc, zero_comp, wideKernelComparisonObstruction] using h
  · intro h
    rw [wideKernelComparisonObstruction, ← Category.assoc, h, zero_comp]

/-- Exactness of the actual row is exactly vanishing of the native original comparison defect. -/
theorem wideKernelComparisonRow_exact_iff_isZero_defect :
    (wideKernelComparisonRow F f K).Exact ↔ IsZero (wideKernelComparisonDefect F f K) :=
  (wideKernelComparisonRow F f K).exact_iff_isZero_homology.trans
    (Iso.isZero_iff (wideKernelComparisonRow F f K).homologyIsoCokernelLift)

/-- Actual epic family comparison is equivalent to zero original homology defect. -/
theorem wideJointKernelComparison_epi_iff_isZero_defect :
    Epi (wideJointKernelComparison F f K) ↔ IsZero (wideKernelComparisonDefect F f K) :=
  (wideKernelComparisonRow_exact_iff_epi F f K).symm.trans
    (wideKernelComparisonRow_exact_iff_isZero_defect F f K)

end CategoryTheory.Limits.JointEquations

