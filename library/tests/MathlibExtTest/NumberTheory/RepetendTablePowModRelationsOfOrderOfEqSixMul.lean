/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTablePowModRelationsOfOrderOfEqSixMul
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! # Tests for the residues of the powers of a repetend base of order `6 * p ^ j` -/

namespace MathlibExtTest.NumberTheory.RepetendTablePowModRelationsOfOrderOfEqSixMul

open MetaMathlibExt

/-- `3` has order `6 = 6 * 7 ^ 0` modulo `7`. -/
private theorem orderOf_three_seven : orderOf (3 : ZMod (7 ^ 1)) = 6 * 7 ^ 0 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  norm_num at hm
  interval_cases m <;> decide

/-- With `p = 7`, `i = 1`, `j = 0` and `B = 3`: `3 + 5 = 7 + 1` and `3 ^ 3 % 7 = 7 - 1`. -/
example :
    3 ^ 7 ^ 0 % 7 ^ 1 + 3 ^ (5 * 7 ^ 0) % 7 ^ 1 = 7 ^ 1 + 1 ∧
      3 ^ (3 * 7 ^ 0) % 7 ^ 1 = 7 ^ 1 - 1 :=
  let h := pow_mod_relations_of_orderOf_eq_six_mul 7 1 0 3 (by norm_num) (by norm_num)
    orderOf_three_seven
  ⟨h.2.2.1, h.2.2.2.1⟩

/-- `3` is a primitive root modulo `49`: its order is `42 = 6 * 7`. -/
private theorem orderOf_three_fortyNine : orderOf (3 : ZMod (7 ^ 2)) = 6 * 7 ^ 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  norm_num at hm
  interval_cases m <;> decide

/-- With `p = 7`, `i = 2`, `j = 1` and `B = 3`, so `Q = 7`: the residue of `3 ^ 14` modulo `49` is
one less than that of `3 ^ 7`, and `7 ^ 2 ≡ 7 [MOD 42]`. -/
example :
    3 ^ (2 * 7 ^ 1) % 7 ^ 2 = 3 ^ 7 ^ 1 % 7 ^ 2 - 1 ∧ (7 ^ 1) ^ 2 ≡ 7 ^ 1 [MOD 6 * 7 ^ 1] :=
  let h := pow_mod_relations_of_orderOf_eq_six_mul 7 2 1 3 (by norm_num) (by norm_num)
    orderOf_three_fortyNine
  ⟨h.1, h.2.2.2.2⟩

/-- For every base `B` of order `6` modulo `7`, the residues of `B` and `B ^ 5` add up to `8`. -/
example (B : ℕ) (hB : orderOf (B : ZMod 7) = 6) : B % 7 + B ^ 5 % 7 = 8 := by
  have h := pow_mod_relations_of_orderOf_eq_six_mul 7 1 0 B (by norm_num) (by norm_num)
    (by simpa using hB)
  simpa using h.2.2.1

end MathlibExtTest.NumberTheory.RepetendTablePowModRelationsOfOrderOfEqSixMul
