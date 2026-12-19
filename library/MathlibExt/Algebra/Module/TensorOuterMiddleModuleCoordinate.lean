/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorOuterMiddleNaturality

/-!
# The enveloping-linear outer-middle coordinate

The constructed outer-module action makes the original coordinate map an
equivalence of modules over `A ⊗[k] Aᵐᵒᵖ`. Its function is the existing
coordinate, and its scalar law is the proved coordinate action square.
Semiring and semimodule hypotheses remain sufficient.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open MulOpposite

namespace TensorProduct.OuterMiddleAction

universe u v w

variable (k : Type u) [CommSemiring k]
variable (A : Type v) [Semiring A] [Algebra k A]
variable (V : Type w) [AddCommMonoid V] [Module k V]

/-- The actual coordinate is linear over the noncommutative enveloping semiring. -/
def coordinateModuleEquiv :
    letI := outerModule k A V
    A ⊗[k] (V ⊗[k] A) ≃ₗ[A ⊗[k] Aᵐᵒᵖ] (A ⊗[k] Aᵐᵒᵖ) ⊗[k] V := by
  letI := outerModule k A V
  exact
    { (TensorPower.outerTensorCoordinate k A V).toAddEquiv with
      map_smul' := fun z y => coordinate_smul z y }

/-- The module coordinate retains the function of the constructed semimodule coordinate. -/
@[simp]
theorem coordinateModuleEquiv_apply (y : A ⊗[k] (V ⊗[k] A)) :
    letI := outerModule k A V
    coordinateModuleEquiv k A V y = TensorPower.outerTensorCoordinate k A V y := rfl

/-- The inverse module coordinate retains the original inverse coordinate function. -/
@[simp]
theorem coordinateModuleEquiv_symm_apply (y : (A ⊗[k] Aᵐᵒᵖ) ⊗[k] V) :
    letI := outerModule k A V
    (coordinateModuleEquiv k A V).symm y = (TensorPower.outerTensorCoordinate k A V).symm y := rfl

/-- Pure tensors have the same enveloping coordinate in the stronger linear equivalence. -/
@[simp]
theorem coordinateModuleEquiv_tmul (a b : A) (x : V) :
    letI := outerModule k A V
    coordinateModuleEquiv k A V (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      (a ⊗ₜ[k] op b) ⊗ₜ[k] x := by
  letI := outerModule k A V
  simpa only [coordinateModuleEquiv_apply] using TensorPower.outerTensorCoordinate_tmul k A V a b x

end TensorProduct.OuterMiddleAction
