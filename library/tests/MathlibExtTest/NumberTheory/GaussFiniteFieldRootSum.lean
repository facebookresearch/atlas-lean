/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussFiniteFieldRootSum
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The primitive fourth roots in F₅ have sum zero, whereas the sole root of order one is 1.
example : ∑ u ∈ primitiveRoots 4 (ZMod 5), u = 0 := by
  have h := sum_primitiveRoots_zmod (p := 5) (d := 4) (by decide)
  simpa only [show ArithmeticFunction.moebius 4 = 0 by decide +kernel, Int.cast_zero] using h

#print axioms sum_primitiveRoots_zmod
#print axioms gauss_sum_primitiveRoots
