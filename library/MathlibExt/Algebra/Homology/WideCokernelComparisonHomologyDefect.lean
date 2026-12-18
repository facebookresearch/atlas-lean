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
# The actual quotient-comparison invisible kernel is native row homology

Native homology identifies the actual quotient comparison kernel with
the original comparison-row homology. Its cycle inclusion retains the
original chosen quotient object and detects all native homology classes.
The exactness criterion therefore has a literal native defect object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [(wideCokernelComparisonRow F f Q).HasHomology]

/-- The actual invisible quotient-comparison defect is the native comparison kernel. -/
abbrev wideCokernelComparisonDefect : D := kernel (wideJointCokernelComparison F f Q)

/-- Native row homology has its actual cycle inclusion into the original chosen quotient. -/
def wideCokernelComparisonCycle :
    (wideCokernelComparisonRow F f Q).homology ⟶
      cokernel (Sigma.desc (fun i => F.map (f i))) :=
  (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc.hom ≫
    kernel.ι (wideJointCokernelComparison F f Q)

/-- The native comparison-kernel inclusion is reconstructed from the actual row cycle reader. -/
@[reassoc (attr := simp)]
theorem wideCokernelComparisonCycle_native_inclusion :
    (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc.inv ≫
      wideCokernelComparisonCycle F f Q = kernel.ι (wideJointCokernelComparison F f Q) := by
  rw [wideCokernelComparisonCycle, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Actual original homology cycles are killed by the native quotient comparison. -/
@[reassoc (attr := simp)]
theorem wideCokernelComparisonCycle_comp :
    wideCokernelComparisonCycle F f Q ≫ wideJointCokernelComparison F f Q = 0 := by
  rw [wideCokernelComparisonCycle, Category.assoc, kernel.condition, comp_zero]

/-- The actual row cycle inclusion is monic by native kernel universality. -/
theorem wideCokernelComparisonCycle_mono : Mono (wideCokernelComparisonCycle F f Q) := by
  dsimp only [wideCokernelComparisonCycle]
  infer_instance

/-- Individual original homology cycles vanish exactly when their native inclusion vanishes. -/
theorem wideCokernelComparisonCycle_zero_iff {P : D}
    (a : P ⟶ (wideCokernelComparisonRow F f Q).homology) :
    a ≫ wideCokernelComparisonCycle F f Q = 0 ↔ a = 0 := by
  letI := wideCokernelComparisonCycle_mono F f Q
  constructor
  · intro h
    apply (cancel_mono (wideCokernelComparisonCycle F f Q)).mp
    simpa only [zero_comp] using h
  · rintro rfl
    simp only [zero_comp]

/-- Native exactness of the actual quotient row is zero comparison-kernel defect. -/
theorem wideCokernelComparisonRow_exact_iff_isZero_defect :
    (wideCokernelComparisonRow F f Q).Exact ↔ IsZero (wideCokernelComparisonDefect F f Q) :=
  (wideCokernelComparisonRow F f Q).exact_iff_isZero_homology.trans
    (Iso.isZero_iff (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc)

/-- Actual monic quotient comparison is equivalent to zero original homology defect. -/
theorem wideJointCokernelComparison_mono_iff_isZero_defect :
    Mono (wideJointCokernelComparison F f Q) ↔ IsZero (wideCokernelComparisonDefect F f Q) :=
  (wideCokernelComparisonRow_exact_iff_mono F f Q).symm.trans
    (wideCokernelComparisonRow_exact_iff_isZero_defect F f Q)

end CategoryTheory.Limits.JointEquations

