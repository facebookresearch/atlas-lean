/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.MoveToFrontRandomRequests
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for move-to-front under independent requests

* Two items of probabilities $1/4$ and $3/4$, the rare one first in the list: the first request
  costs $7/4$ on average, and every later one $11/8$.
* Three items of probability $1/3$, in the initial list $(1, 2, 3)$: the mean cost after $t$
  requests is $2$ for every $t$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.Algorithms.Lean.Online.MoveToFrontRandomRequests

open Finset Cslib.Algorithms.Lean.Online.ListUpdate Cslib.MachineLearning.DistinctTries
  Cslib.Algorithms.Lean.Online.MoveToFrontRandomRequests

/-- Two items of probabilities $1/4$ and $3/4$, the rare one first in the list: the first request
costs $7/4$ on average, and every later one $11/8$. -/
example (t : ℕ) : meanCost ![(1 / 4 : ℝ), 3 / 4] [0, 1] 0 = 7 / 4 ∧
    meanCost ![(1 / 4 : ℝ), 3 / 4] [0, 1] (t + 1) = 11 / 8 := by
  have hp : ∀ k, 0 < ![(1 / 4 : ℝ), 3 / 4] k := fun k => by fin_cases k <;> norm_num
  have hp1 : ∑ k, ![(1 / 4 : ℝ), 3 / 4] k = 1 := by norm_num [Fin.sum_univ_succ]
  have hall : ∀ x : Fin 2, x ∈ [0, 1] := fun x => by fin_cases x <;> simp
  refine ⟨?_, ?_⟩
  · simp [meanCost, mtfFinal, accessCost, Fin.sum_univ_succ]
    norm_num
  · rw [meanCost_eq hp hp1 (by decide) hall, (calibrated_tries hp).1, hp1]
    simp [Fin.sum_univ_succ, sum_erase_eq_sub]
    norm_num

/-- Three items of probability $1/3$, in the initial list $(1, 2, 3)$: the mean cost after $t$
requests is $2$ for every $t$. -/
example (t : ℕ) : meanCost (fun _ : Fin 3 => (1 / 3 : ℝ)) [0, 1, 2] t = 2 := by
  have hp : ∀ k : Fin 3, 0 < (fun _ : Fin 3 => (1 / 3 : ℝ)) k := fun k => by norm_num
  have hp1 : ∑ k : Fin 3, (fun _ : Fin 3 => (1 / 3 : ℝ)) k = 1 := by norm_num
  have hall : ∀ x : Fin 3, x ∈ [0, 1, 2] := fun x => by fin_cases x <;> simp
  rw [meanCost_eq hp hp1 (by decide) hall, (calibrated_tries hp).1, hp1]
  simp [Fin.sum_univ_succ, sum_erase_eq_sub]
  norm_num

end CSLibExtTest.Algorithms.Lean.Online.MoveToFrontRandomRequests
