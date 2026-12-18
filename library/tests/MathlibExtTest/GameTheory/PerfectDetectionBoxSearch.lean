/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.PerfectDetectionBoxSearch
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory.PerfectDetectionBoxSearch Matrix

namespace MathlibExtTest.GameTheory.PerfectDetectionBoxSearch

private noncomputable def times : Fin 3 → ℝ := ![2, 5, 9]
private theorem pos (i : Fin 3) : 0 < times i := by fin_cases i <;> norm_num [times]

private theorem amount : value times = 183 / 16 := by norm_num [value, times, Fin.sum_univ_succ]

-- Reversing the order changes the time to the middle target, even though its own cost is fixed.
example : elapsed times (Equiv.refl _) 1 = 7 ∧ elapsed times (Equiv.swap 0 2) 1 = 14 := by
  norm_num (config := { decide := true }) [elapsed, times, Fin.sum_univ_succ]

-- The heaviest box has hiding probability 9/16. Either specified search permutation that
-- begins there gets 9/32, not 9/16; there are two possible orders of the other boxes.
example : (hider times pos).weights 2 = 9 / 16 ∧
    (searcher times pos).weights (Equiv.swap 0 2) = 9 / 32 ∧
    (searcher times pos).weights ((Equiv.swap 1 2).trans (Equiv.swap 0 2)) = 9 / 32 := by
  norm_num [hider, searcher, StdSimplex.ofWeights_weights, times, Fin.sum_univ_succ,
    Equiv.swap_apply_def, Fin.ext_iff, Nat.factorial]

-- Deviate to the fixed search 0,1,2. The optimal hider still obtains the value, whereas
-- a hider who targets the last box now obtains all 16 time units, strictly more.
example : payoff times (hider times pos) (StdSimplex.single (Equiv.refl _)) = 183 / 16 ∧
    value times < payoff times (StdSimplex.single 2) (StdSimplex.single (Equiv.refl _)) := by
  refine ⟨((saddle_value _ pos).1 _).trans amount, ?_⟩
  rw [amount]
  simp [payoff, Matrix.mulVec, dotProduct, StdSimplex.single, Finsupp.single_apply,
    elapsed, Fin.sum_univ_succ, times]
  norm_num

-- With just one box its entire search time is charged, regardless of the strategies.
example (a : ℝ) (ha : 0 < a) : value (fun _ : Fin 1 => a) = a := by
  simp [value]; field_simp; ring

#print axioms MathlibExt.GameTheory.PerfectDetectionBoxSearch.saddle_value
#print axioms MathlibExt.GameTheory.PerfectDetectionBoxSearch.minimax_value

end MathlibExtTest.GameTheory.PerfectDetectionBoxSearch
