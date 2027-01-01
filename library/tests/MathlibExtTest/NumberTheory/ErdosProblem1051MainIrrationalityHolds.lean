/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem1051MainIrrationalityHolds

open MathlibExt.NumberTheory.ErdosProblem1051Wanted

example (b : ℤ) (hb : 1 < b) : Irrational (ErdosSeries (fun n => b ^ (2 ^ n : ℕ))) := by
  apply mainIrrationality_holds
  · exact (pow_right_strictMono₀ hb).comp (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)))
  · have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
    refine ⟨b, hb', Filter.Eventually.of_forall fun n => ?_⟩
    rw [Int.cast_pow, one_div]
    exact le_of_eq (by
      simpa using (Real.pow_rpow_inv_natCast (zero_le_one.trans hb'.le)
        (show (2 : ℕ) ^ n ≠ 0 by positivity)).symm)

-- The growth condition only constrains the tail, so the first denominator can vanish.
example : Irrational (ErdosSeries (fun n => if n = 0 then 0 else (2 : ℤ) ^ (2 ^ n : ℕ))) := by
  apply mainIrrationality_holds
  · apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n = 0
    · norm_num [hn]
    · simp only [hn, Nat.succ_ne_zero, ite_false]
      exact pow_right_strictMono₀ (by decide : 1 < (2 : ℤ))
        (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self n))
  · refine ⟨2, by norm_num, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
    simp only [show n ≠ 0 by omega, ite_false, Int.cast_pow, one_div]
    simpa using (Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℕ) ^ n ≠ 0 by positivity)).symm.le
