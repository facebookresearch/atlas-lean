/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePartialEulerHolomorphic

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterlePartialEulerHolomorphic`. -/

namespace OesterlePartialEulerHolomorphicTest

open MetaMathlibExt.OesterleFundamentalIdentity

#check @partialEuler_holomorphic

/-- With all coefficients zero, `G(U, 1) ≠ 0`. -/
example (U : ℝ) : partialEuler (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) U 1 ≠ 0 :=
  (partialEuler_holomorphic (fun p _ => by simp [Real.sqrt_nonneg]) U).2.1

end OesterlePartialEulerHolomorphicTest
