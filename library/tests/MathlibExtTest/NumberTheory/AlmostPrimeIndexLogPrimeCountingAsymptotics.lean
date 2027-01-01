/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndexLogPrimeCountingAsymptotics
import Mathlib.Analysis.Asymptotics.Ring

open Asymptotics Filter Real MetaMathlibExt

-- Specializing to natural inputs removes the floor without shifting the prime index.
example : (fun n : ℕ => log (Nat.primeCounting n) -
    (log n - log (log n) + 1 / log n + 3 / (2 * log n ^ 2))) =O[atTop]
    fun n => 1 / log n ^ 3 := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    log_primeCounting_asymptotics.1.comp_tendsto tendsto_natCast_atTop_atTop

example : (fun n : ℕ => log (log (Nat.primeCounting n)) -
    (log (log n) - log (log n) / log n - log (log n) ^ 2 / (2 * log n ^ 2) + 1 / log n ^ 2))
    =O[atTop] fun n => log (log n) ^ 3 / log n ^ 3 := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    log_primeCounting_asymptotics.2.1.comp_tendsto tendsto_natCast_atTop_atTop

-- Move the outside factor back to the left: this checks the order of the third remainder.
example : (fun x : ℝ => log x / log (Nat.primeCounting ⌊x⌋₊) -
    (1 + log (log x) / log x + (log (log x) ^ 2 - 1) / log x ^ 2 +
      log (log x) ^ 3 / log x ^ 3)) =O[atTop] fun x => log (log x) / log x ^ 3 := by
  refine ((isBigO_refl log atTop).mul log_primeCounting_asymptotics.2.2).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [mul_sub, mul_one_div, ← mul_assoc, mul_one_div, div_self (log_pos hx).ne', one_mul]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl := log_pos hx
    field_simp
