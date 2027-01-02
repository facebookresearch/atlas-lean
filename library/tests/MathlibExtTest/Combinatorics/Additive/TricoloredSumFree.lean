/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.TricoloredSumFree

/-!
# Tests for tricolored sum-free sets

A set of two triples in `ZMod 3`, a family that is not tricolored sum-free, and the bound for the
powers of `ZMod 3`.
-/

namespace MathlibExtTest.Combinatorics.TricoloredSumFree

open MathlibExt.Combinatorics.TricoloredSumFree

-- The triples `(0, 0, 0)` and `(1, 1, 1)` form a tricolored sum-free set in `ZMod 3`.
example : IsTricoloredSumFree (![0, 1] : Fin 2 → ZMod 3) ![0, 1] ![0, 1] := by
  unfold IsTricoloredSumFree
  decide

-- All three constant triples do not: `0 + 1 + 2 = 0`.
example : ¬ IsTricoloredSumFree (![0, 1, 2] : Fin 3 → ZMod 3) ![0, 1, 2] ![0, 1, 2] := by
  unfold IsTricoloredSumFree
  decide

-- The zero-sum array.
example : sumZeroTensor (ZMod 3) ℚ 0 1 2 = 1 ∧ sumZeroTensor (ZMod 3) ℚ 0 1 1 = 0 := by
  constructor <;> simp [sumZeroTensor] <;> decide

-- In `(ZMod 3) ^ n` every element has order at most `3`, so the bound applies with `m = 3`.
example (n : ℕ) {ι : Type} {x y z : ι → Fin n → ZMod 3} (h : IsTricoloredSumFree x y z) :
    (Nat.card ι : ℝ) ≤ 3 * ((3 : ℝ) ^ n) ^ (1 - sumFreeConstant / 3) := by
  have hm : AddSubgroup.closure {h : Fin n → ZMod 3 | addOrderOf h ≤ 3} = ⊤ := by
    rw [show {h : Fin n → ZMod 3 | addOrderOf h ≤ 3} = Set.univ from
      Set.eq_univ_of_forall fun h => addOrderOf_le_of_nsmul_eq_zero (by norm_num) (by
        ext i
        have h3 : (3 : ZMod 3) = 0 := by decide
        simp [nsmul_eq_mul, h3])]
    exact AddSubgroup.closure_univ
  simpa using h.card_le_three_mul_rpow hm

end MathlibExtTest.Combinatorics.TricoloredSumFree
