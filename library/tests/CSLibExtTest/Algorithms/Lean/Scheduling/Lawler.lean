/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Scheduling.Lawler
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A changing-horizon example, signed lateness, cycles, ties and monotonicity. -/

namespace Cslib.Algorithms.Lean.Lawler.Tests

private def graph {n : ℕ} (adj : Fin n → List (Fin n)) : DirectedAdjacency (Fin n) where
  vertices := List.finRange n
  vertices_nodup := List.nodup_finRange n
  vertices_complete := List.mem_finRange
  adjacency := adj

-- The only arc is 0 → 3. Job 2 pays its finish time plus 6; job 3 pays twice its finish time.
private def g : DirectedAdjacency (Fin 4) := graph ![[3], [], [], []]
private def p : Fin 4 → ℕ := ![1,2,2,2]
private def f (j : Fin 4) (t : ℕ) := if j = 2 then t + 6 else if j = 3 then 2 * t else t
private def order : List (Fin 4) := [2,0,3,1]
-- Compute through the public equations for the optional minimum and its tie rule.
attribute [local cbv_eval] List.minOn?_nil List.minOn?_cons minOn_eq_ite
private theorem output : schedule g p f = some order := by
  cbv

-- The sink predicate alone does not require membership, unlike the list of eligible jobs.
example : Sink g [] 0 ∧ 0 ∉ sinks g [] := by simp [Sink, sinks]

-- At time 7 the sinks have costs 7,13,14, so 1 is fixed last. At time 5 the
-- comparison between 2 and 3 reverses. Freezing all costs at 7 would give [0,3,2,1].
example : peak p f 0 order = 10 ∧ peak p f 0 [0,3,2,1] = 11 ∧
    peak p f 0 [0,1,2,3] = 14 := by decide

example : TopologicalSort.IsTopologicalOrder g order ∧ IsLeast
    {z : ℕ | ∃ s, TopologicalSort.IsTopologicalOrder g s ∧ ∃ idle : Fin 4 → ℕ,
      peak (fun j => idle j + p j) f 0 s = z} 10 := by
  have mono (j : Fin 4) : Monotone (f j) := by
    intro a b h; unfold f; split <;> first | omega | (split <;> omega)
  exact schedule_isLeast output mono

-- Dates exceed all completion times. The answer is negative, not zero tardiness.
private def due : Fin 4 → ℤ := ![10,8,9,12]
private def dueOrder : List (Fin 4) := [1,2,0,3]

example : schedule g p (lateness due) = some dueOrder ∧
    peak p (lateness due) 0 dueOrder = ((-5 : ℤ) : WithBot ℤ) := by
  constructor
  · cbv
  · decide

-- The value also agrees with the existing, independently defined maximum lateness.
example : Cslib.Scheduling.SingleMachine.maxLateness (fun j => (p j : ℤ)) due dueOrder =
    ((-5 : ℤ) : WithBot ℤ) := by
  rw [← peak_lateness_eq_maxLateness p due (show Cslib.Scheduling.SingleMachine.IsSchedule
    dueOrder from ⟨by decide, by decide⟩)]; decide

-- Job 0 has a later due date than 3, but cannot be put last when both remain.
example : schedule (graph (n := 2) ![[1],[]]) (fun _ => 0)
    (lateness (![100, 1] : Fin 2 → ℤ)) = some [0,1] := by
  cbv

-- Both choices are legal ties. Permuting the enumeration changes which sink is
-- chosen last, without changing the optimum.
private def revJobs : DirectedAdjacency (Fin 2) where
  vertices := [1,0]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency _ := []

example : schedule (graph (n := 2) (fun _ => [])) (fun _ => 1) (fun _ _ => 4) = some [1,0] ∧
    schedule revJobs (fun _ => 1) (fun _ _ => 4) = some [0,1] := by
  cbv

-- Empty input succeeds, while a directed cycle (even after removing an isolated job)
-- and a self-loop have no complete schedule.
example : schedule (graph (n := 0) (fun _ => [])) (fun _ => 1) (fun _ _ => 4) = some [] ∧
    schedule (graph (n := 3) ![[1],[0],[]]) (fun _ => 1) (fun _ _ => 4) = none ∧
    schedule (graph (n := 1) ![[0]]) (fun _ => 1) (fun _ _ => 4) = none := by
  cbv

-- Monotonicity matters: one job with decreasing completion cost strictly benefits
-- from four units of initial idle time.
example : peak (fun _ : Unit => 1) (fun _ t => 5 - t) 0 [()] = 4 ∧
    peak (fun _ : Unit => 4 + 1) (fun _ t => 5 - t) 0 [()] = 0 := by decide

end Cslib.Algorithms.Lean.Lawler.Tests
