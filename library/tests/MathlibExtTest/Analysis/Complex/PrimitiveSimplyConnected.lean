/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PrimitiveSimplyConnected
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for primitives on simply connected domains

The reciprocal `z ↦ z⁻¹` is holomorphic on the open right half-plane, which is convex and so
simply connected; `DifferentiableOn.isExactOn_of_isSimplyConnected` gives it a primitive there, a
branch of the logarithm.
-/

open Set

namespace MathlibExtTest.Analysis.Complex.PrimitiveSimplyConnected

/-- The open right half-plane is simply connected, being convex and nonempty. -/
private lemma isSimplyConnected_re_pos : IsSimplyConnected {z : ℂ | 0 < z.re} := by
  have := (convex_halfSpace_re_gt (r := 0)).contractibleSpace ⟨1, by simp⟩
  exact SimplyConnectedSpace.ofContractible _

/-- `z ↦ z⁻¹` has a primitive on the open right half-plane. -/
example : Complex.IsExactOn (fun z : ℂ => z⁻¹) {z : ℂ | 0 < z.re} :=
  DifferentiableOn.isExactOn_of_isSimplyConnected (isOpen_lt continuous_const Complex.continuous_re)
    isSimplyConnected_re_pos fun z hz =>
      (differentiableAt_inv (fun h => by simp [h] at hz)).differentiableWithinAt

end MathlibExtTest.Analysis.Complex.PrimitiveSimplyConnected
