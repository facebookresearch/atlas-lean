/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonTransformationAdditivity

/-!
# Original integer natural components retain scalar action on native row homology

The original scalar natural transformation is the native integer multiple
of the functor identity. The actual comparison-row transformation and
native additive homology map retain that integer. These statements use
local homology data and impose no exactness or flatness condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]
  [(wideKernelComparisonRow F f K).HasHomology]

/-- Actual scalar natural components act by that same scalar on original kernel-row homology. -/
theorem wideKernelComparisonHomology_scalar_id (n : ℤ) :
    ShortComplex.homologyMap (wideKernelComparisonRowTransformation F F f K (n • 𝟙 F)) =
      n • 𝟙 (wideKernelComparisonRow F f K).homology := by
  rw [wideKernelComparisonRowTransformation_scalar_id]
  let h : (wideKernelComparisonRow F f K ⟶ wideKernelComparisonRow F f K) →+
      ((wideKernelComparisonRow F f K).homology ⟶ (wideKernelComparisonRow F f K).homology) :=
    AddMonoidHom.mk' ShortComplex.homologyMap (fun a b => ShortComplex.homologyMap_add)
  exact (h.map_zsmul n (𝟙 _)).trans
    (congrArg (fun m => n • m) (ShortComplex.homologyMap_id _))

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]
  [(wideCokernelComparisonRow F f Q).HasHomology]

/-- Actual scalar natural components act by that same scalar on original quotient-row homology. -/
theorem wideCokernelComparisonHomology_scalar_id (n : ℤ) :
    ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F F f Q (n • 𝟙 F)) =
      n • 𝟙 (wideCokernelComparisonRow F f Q).homology := by
  rw [wideCokernelComparisonRowTransformation_scalar_id]
  let h : (wideCokernelComparisonRow F f Q ⟶ wideCokernelComparisonRow F f Q) →+
      ((wideCokernelComparisonRow F f Q).homology ⟶ (wideCokernelComparisonRow F f Q).homology) :=
    AddMonoidHom.mk' ShortComplex.homologyMap (fun a b => ShortComplex.homologyMap_add)
  exact (h.map_zsmul n (𝟙 _)).trans
    (congrArg (fun m => n • m) (ShortComplex.homologyMap_id _))

end Cokernel

end CategoryTheory.Limits.JointEquations
