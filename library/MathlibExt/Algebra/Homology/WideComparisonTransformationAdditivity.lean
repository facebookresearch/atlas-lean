/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowTransformations
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowTransformations
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Actual natural coefficients retain addition and integer scaling on comparison rows

Original row transformations are additive in the actual natural
components. Native product and coproduct projection equations prove
additivity; integer scaling follows from the native additive-hom rule.
Scalar multiples of identity therefore act by that same scalar on the
original row. No linearity of either functor over an extra ring is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => G.obj (Y i))]

/-- Actual addition of natural components gives addition of original kernel comparison rows. -/
theorem wideKernelComparisonRowTransformation_add (a b : F ⟶ G) :
    wideKernelComparisonRowTransformation F G f K (a + b) =
      wideKernelComparisonRowTransformation F G f K a +
        wideKernelComparisonRowTransformation F G f K b := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · change Pi.map (fun i => a.app (Y i) + b.app (Y i)) =
      Pi.map (fun i => a.app (Y i)) + Pi.map (fun i => b.app (Y i))
    apply Pi.hom_ext
    intro i
    rw [Pi.map_π, Preadditive.add_comp, Pi.map_π, Pi.map_π, Preadditive.comp_add]

/-- Native integer scaling retains the original natural kernel-row transformation. -/
theorem wideKernelComparisonRowTransformation_zsmul (a : F ⟶ G) (n : ℤ) :
    wideKernelComparisonRowTransformation F G f K (n • a) =
      n • wideKernelComparisonRowTransformation F G f K a := by
  let h := AddMonoidHom.mk' (wideKernelComparisonRowTransformation F G f K)
    (wideKernelComparisonRowTransformation_add F G f K)
  exact h.map_zsmul n a

/-- Original scalar identity coefficients give the actual scalar identity kernel-row map. -/
theorem wideKernelComparisonRowTransformation_scalar_id (n : ℤ) :
    wideKernelComparisonRowTransformation F F f K (n • 𝟙 F) =
      n • 𝟙 (wideKernelComparisonRow F f K) := by
  rw [wideKernelComparisonRowTransformation_zsmul, wideKernelComparisonRowTransformation_id]

/-- Actual differences of natural components retain the original kernel-row differences. -/
theorem wideKernelComparisonRowTransformation_sub (a b : F ⟶ G) :
    wideKernelComparisonRowTransformation F G f K (a - b) =
      wideKernelComparisonRowTransformation F G f K a -
        wideKernelComparisonRowTransformation F G f K b := by
  let h := AddMonoidHom.mk' (wideKernelComparisonRowTransformation F G f K)
    (wideKernelComparisonRowTransformation_add F G f K)
  exact h.map_sub a b

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => G.obj (Y i))]

/-- Actual addition of natural components gives addition of original quotient comparison rows. -/
theorem wideCokernelComparisonRowTransformation_add (a b : F ⟶ G) :
    wideCokernelComparisonRowTransformation F G f Q (a + b) =
      wideCokernelComparisonRowTransformation F G f Q a +
        wideCokernelComparisonRowTransformation F G f Q b := by
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => a.app (Y i) + b.app (Y i)) =
      Sigma.map (fun i => a.app (Y i)) + Sigma.map (fun i => b.app (Y i))
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map, Preadditive.comp_add, Sigma.ι_map,
      Sigma.ι_map, Preadditive.add_comp]
  · rfl
  · rfl

/-- Native integer scaling retains actual original quotient-row transformations. -/
theorem wideCokernelComparisonRowTransformation_zsmul (a : F ⟶ G) (n : ℤ) :
    wideCokernelComparisonRowTransformation F G f Q (n • a) =
      n • wideCokernelComparisonRowTransformation F G f Q a := by
  let h := AddMonoidHom.mk' (wideCokernelComparisonRowTransformation F G f Q)
    (wideCokernelComparisonRowTransformation_add F G f Q)
  exact h.map_zsmul n a

/-- Actual scalar identity coefficients give scalar identity on the original quotient row. -/
theorem wideCokernelComparisonRowTransformation_scalar_id (n : ℤ) :
    wideCokernelComparisonRowTransformation F F f Q (n • 𝟙 F) =
      n • 𝟙 (wideCokernelComparisonRow F f Q) := by
  rw [wideCokernelComparisonRowTransformation_zsmul, wideCokernelComparisonRowTransformation_id]

/-- Actual differences of original natural components retain quotient-row differences. -/
theorem wideCokernelComparisonRowTransformation_sub (a b : F ⟶ G) :
    wideCokernelComparisonRowTransformation F G f Q (a - b) =
      wideCokernelComparisonRowTransformation F G f Q a -
        wideCokernelComparisonRowTransformation F G f Q b := by
  let h := AddMonoidHom.mk' (wideCokernelComparisonRowTransformation F G f Q)
    (wideCokernelComparisonRowTransformation_add F G f Q)
  exact h.map_sub a b

end Cokernel

end CategoryTheory.Limits.JointEquations
