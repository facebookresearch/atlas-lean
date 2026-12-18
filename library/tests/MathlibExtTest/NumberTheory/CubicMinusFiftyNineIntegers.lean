/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicMinusFiftyNineIntegers

open MetaMathlibExt Polynomial

example : let p : ℚ[X] := X^3+2*X+1; let t := AdjoinRoot.root p
    IsIntegral ℤ (t^2+1) := by
  change _ ∈ integralClosure ℤ _
  rw [← cubic_minus_fifty_nine_integral_basis.2.2]
  exact add_mem (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _) (one_mem _)
