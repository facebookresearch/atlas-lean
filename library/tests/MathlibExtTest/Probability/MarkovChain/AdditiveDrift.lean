/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AdditiveDrift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for additive drift on finite Markov chains

The chain on `{0, 1}` that moves from `1` to `0` with probability `1 / 2` and otherwise stays,
with `0` absorbing, and the target set `{0}`:

* from `1` the chain is still outside `{0}` at time `1` with probability `1 / 2`, and at every
  time `t` with probability `(1 / 2)^t`;
* the potential `g = (0, 2)` falls by `1` in one step from `1`, so the additive drift theorem
  bounds the expected hitting time from `1` by `2`, and the bound is attained;
* the expected hitting time from the target is `0`.

Under the identity matrix the chain never moves, and the expected hitting time of `{0}` from
`1` is `∞`.
-/

namespace MathlibExtTest.Probability.MarkovChain.AdditiveDrift

open Matrix
open scoped ENNReal

-- From `1`, move to `0` with probability `1 / 2`; `0` is absorbing.
private noncomputable def halt : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 1 / 2, 1 / 2]

private theorem halt_nonneg : ∀ x y, 0 ≤ halt x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [halt]

private theorem halt_mem : halt ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.2 ⟨halt_nonneg, fun x => ?_⟩
  fin_cases x <;> norm_num [halt, Fin.sum_univ_two]

/-- From `1` the chain is still outside `{0}` at time `t` with probability `(1 / 2)^t`. -/
theorem hittingSurvival_halt (t : ℕ) : hittingSurvival halt {0} t 1 = (1 / 2) ^ t := by
  induction t with
  | zero => simp [hittingSurvival_zero_of_notMem (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by simp)]
  | succ t ih =>
    rw [hittingSurvival_succ_of_notMem (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by simp),
      Fin.sum_univ_two, hittingSurvival_of_mem (show (0 : Fin 2) ∈ ({0} : Set (Fin 2)) by simp),
      ih, pow_succ]
    norm_num [halt]
    ring

/-- The survival probabilities lie in `[0, 1]`. -/
example (t : ℕ) (x : Fin 2) :
    0 ≤ hittingSurvival halt {0} t x ∧ hittingSurvival halt {0} t x ≤ 1 :=
  ⟨hittingSurvival_nonneg halt_nonneg t x, hittingSurvival_le_one halt_mem t x⟩

/-- The additive drift theorem with the potential `g = (0, 2)` and `c = 1` bounds the expected
hitting time of `{0}` from `1` by `2`. -/
example : expectedHittingTime halt {0} 1 ≤ 2 := by
  have h := expectedHittingTime_le_of_drift (A := {0}) halt_nonneg (g := ![0, 2])
    (fun x => by fin_cases x <;> norm_num) one_pos (fun x hx => by
      fin_cases x
      · simp at hx
      · norm_num [halt, Fin.sum_univ_two]) 1
  simpa using h

/-- The bound is attained: the expected hitting time of `{0}` from `1` is `∑_t (1 / 2)^t = 2`. -/
example : expectedHittingTime halt {0} 1 = 2 := by
  simp only [expectedHittingTime, hittingSurvival_halt]
  have h : ∀ t : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ t) = (2⁻¹ : ℝ≥0∞) ^ t := fun t => by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  simp_rw [h, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- The expected hitting time from the target is `0`. -/
example : expectedHittingTime halt {0} 0 = 0 :=
  expectedHittingTime_of_mem (by simp)

/-- Under the identity matrix the chain started at `1` never reaches `{0}`. -/
example : expectedHittingTime (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} 1 = ∞ := by
  have h : ∀ t, hittingSurvival (1 : Matrix (Fin 2) (Fin 2) ℝ) {0} t 1 = 1 := by
    intro t
    induction t with
    | zero => exact hittingSurvival_zero_of_notMem (by simp)
    | succ t ih =>
      rw [hittingSurvival_succ_of_notMem (by simp), Fin.sum_univ_two,
        hittingSurvival_of_mem (show (0 : Fin 2) ∈ ({0} : Set (Fin 2)) by simp), ih]
      simp
  simp only [expectedHittingTime, h, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end MathlibExtTest.Probability.MarkovChain.AdditiveDrift
