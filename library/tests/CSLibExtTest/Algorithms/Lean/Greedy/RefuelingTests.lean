/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.Refueling
import Mathlib.Tactic

/-! # Tests for the fewest refueling stops

The points $0, 3, 5, 9, 10$: the start, three stations and the destination.

* With the range $5$, greedy stops at $5$ only, one stop, while stopping at every station is a plan
  with three stops.
* With the range $3$, no plan exists, since the gap from $5$ to $9$ is $4$.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.Refueling

open Cslib.Algorithms.Lean.Refueling

-- the points `0, 3, 5, 9, 10`
private noncomputable def d : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then 3 else
  if i = 2 then 5 else if i = 3 then 9 else 10 + (i - 4 : ℝ)

private lemma d_mono : StrictMonoOn d (Set.Iic (3 + 1)) := by
  intro i hi j hj hij
  simp only [Set.mem_Iic] at hi hj
  interval_cases i <;> interval_cases j <;> norm_num [d] at hij ⊢

private lemma gaps : ∀ i ≤ 3, d (i + 1) - d i ≤ 5 := by
  intro i hi
  interval_cases i <;> norm_num [d]

/-- With the range $5$, greedy stops at the station of position $5$ only. -/
example : greedy d 5 3 = [0, 2, 4] := by
  have h0 : farthest d 5 3 0 = 2 := by
    simp only [farthest, Nat.findGreatest_succ, Nat.findGreatest_zero]
    norm_num [d]
  have h2 : farthest d 5 3 2 = 4 := by
    simp only [farthest, Nat.findGreatest_succ, Nat.findGreatest_zero]
    norm_num [d]
  have h4 : farthest d 5 3 4 = 4 := by
    simp only [farthest, Nat.findGreatest_succ, Nat.findGreatest_zero]
    norm_num [d]
  simp only [greedy, greedyFrom, h0, h2, h4]
  norm_num

/-- With the range $5$, greedy uses at most as many stops as stopping at every station. -/
example : (greedy d 5 3).length ≤ [0, 1, 2, 3, 4].length := by
  refine length_greedy_le d_mono ⟨rfl, rfl, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  norm_num [d]

/-- With the range $5$ the greedy plan is a plan. -/
example : IsPlan d 5 3 (greedy d 5 3) := isPlan_greedy d_mono gaps

/-- With the range $3$ no plan exists. -/
example : ¬ ∃ s, IsPlan d 3 3 s := by
  rw [exists_isPlan_iff d_mono]
  intro h
  have := h 2 (by norm_num)
  norm_num [d] at this

end CSLibExtTest.Algorithms.Lean.Refueling
