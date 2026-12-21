/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerValueBound

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleEulerValueBound`. -/

namespace OesterleEulerValueBoundTest

open MetaMathlibExt.OesterleFundamentalIdentity

#check @norm_partialEuler_one_ge
#check @LocalShapeBelow

/-- With no primes below `U`, the shape condition holds for any `P = ∅`. -/
example (V : ℝ) : LocalShapeBelow (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∅ 0 V := by
  refine ⟨by simp, fun p hp hpU _ => ?_, fun p q hp _ hpU _ _ _ _ _ => ?_⟩
  · exact absurd hpU (not_lt.2 (Nat.cast_nonneg p))
  · exact absurd hpU (not_lt.2 (Nat.cast_nonneg p))

end OesterleEulerValueBoundTest
