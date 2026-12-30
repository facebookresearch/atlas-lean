/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP

/-!
# Tests for integer linear programming in fixed dimension

The decision problem accepts the encoding of a feasible instance in dimension `1` and rejects
the encoding of an instance whose only real solution is not an integer, and feasibility in every
fixed dimension is in `P`.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

-- The constraints `x ≤ 3` and `-x ≤ -2`, solved by `x = 2`.
def feasibleInst : Inst := ([[(1, true)], [(1, false)]], [(3, true), (2, false)])

-- The constraints `2 x ≤ 1` and `-2 x ≤ -1`, solved only by `x = 1/2`.
def infeasibleInst : Inst := ([[(2, true)], [(2, false)]], [(1, true), (1, false)])

example : ilpFixedDec 1 (bitEncode feasibleInst) = true := by
  rw [ilpFixedDec_eq_true_iff]
  refine ⟨feasibleInst, bitDecode_bitEncode _, ⟨by decide, rfl⟩, [2], rfl, fun r hr => ?_⟩
  have hr' : r < 2 := hr
  interval_cases r <;> decide

example : ilpFixedDec 1 (bitEncode infeasibleInst) = false := by
  rw [Bool.eq_false_iff, ne_eq, ilpFixedDec_eq_true_iff]
  rintro ⟨i, hi, -, x, -, hx⟩
  rw [bitDecode_bitEncode, Option.some.injEq] at hi
  subst hi
  have h0 := hx 0 (by decide)
  have h1 := hx 1 (by decide)
  simp [ent, rhs, infeasibleInst, decodeIntILP] at h0 h1
  omega

example : ilpFixedDec 2 ∈ P := ilp_fixed_dim_in_p 2

end CSLibExtTest.Complexity.KeyTheorems.ILPFixedDimInP
