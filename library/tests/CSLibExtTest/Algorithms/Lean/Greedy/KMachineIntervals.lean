/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.KMachineIntervals
meta import CSLibExt.Algorithms.Lean.Greedy.KMachineIntervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! A long provisional job is evicted; touching jobs reuse a machine, while duplicates
at the same time consume two. The optimality test compares with every assignment. -/

namespace Cslib.Algorithms.Lean.IntervalSelection.Tests

open Finset

private def s : Fin 7 → ℕ := ![0,0,1,2,3,4,4]
private def f : Fin 7 → ℕ := ![10,4,2,3,4,6,6]
private def jobs : List (Fin 7) := [6,4,0,2,1,5,3]
private def six : Finset (Fin 7) := {1,2,3,4,5,6}
private def m : Fin 7 → ℕ := ![2,0,1,1,1,1,0]

private theorem proper : ∀ j ∈ jobs, s j < f j := by decide
private theorem witness : Assigned s f 2 six m := by
  unfold Assigned TimeM.IntervalCompatible; decide

-- At time 1 a family containing all seven would require three machines. The
-- explicit six-job assignment and the algorithm's global specification force size 6.
example : (schedule s f 2 jobs).1.card = 6 := by
  obtain ⟨_,ok,best⟩ := schedule_spec s f 2 jobs proper
  have low := best.2 (show 6 ∈ _ from ⟨six,by decide,m,witness,by decide⟩)
  let P := (schedule s f 2 jobs).1
  change P.card = 6; change 6 ≤ P.card at low
  have ub := card_le_univ P
  by_contra bad
  have all : P = univ := eq_univ_of_card P (by simp only [Fintype.card_fin] at *; omega)
  have cap := ok.fits 1
  change (active s f P 1).card ≤ 2 at cap; rw [all] at cap
  exact (by decide : ¬ (active s f univ 1).card ≤ 2) cap

private def require (condition : Bool) (msg : String) : IO Unit :=
  unless condition do throw (IO.userError msg)

private def check : IO Unit := do
  let ans := schedule s f 2 jobs
  require (ans.1 == six) "evict the long job, not the arriving short job"
  require (jobs.map ans.2 == [0,1,2,1,0,1,1]) "actual assignment, including unused index for 0"
  require ((select s f 1 jobs).card == 4) "one machine"
  require ((select s f 7 jobs).card == 7) "spare machines retain every input"
  require ((schedule s f 0 jobs).1 == ∅) "zero machines on proper intervals"
  require ((schedule s f 2 []).1 == ∅) "no jobs"
  require ((select s f 2 [5,5,6]).card == 2) "same identifier twice versus distinct equal jobs"
  require ((select s f 1 [5,6]).sort == [6]) "finish ties evict the smaller identifier"
  require ((select s f 1 [6,5]).sort == [6]) "same tie under reversed input"

#eval check

-- With two simultaneous proper jobs and only one eligible machine per job, two
-- available machines do not suffice if both jobs are restricted to machine zero.
open MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines in
example : ¬FixedIntervalSchedulingEligibleMachinesFeasible
    (2,[(0,1,1,[0]),(0,1,1,[0])],2) := by
  rintro ⟨σ,eligible,conflict,weight⟩
  have size : 2 ≤ (if (σ 0).isSome then 1 else 0) + (if (σ 1).isSome then 1 else 0) := by
    change 2 ≤ ∑ j : Fin 2 with (σ j).isSome, ([(0,1,1,[0]),(0,1,1,[0])] : List Job)[j.val].2.2.1
      at weight
    rw [Finset.sum_filter] at weight
    exact weight.trans_eq (Fin.sum_univ_two (fun j : Fin 2 => if (σ j).isSome then
      ([(0,1,1,[0]),(0,1,1,[0])] : List Job)[j.val].2.2.1 else 0))
  have both (j : Fin 2) : (σ j).isSome := by
    have only : j = 0 ∨ j = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j
    rcases only with rfl | rfl <;> split at size <;> split at size <;> simp_all
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (both 0)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (both 1)
  have ea := eligible 0 a ha; have eb := eligible 1 b hb
  change a.val ∈ [0] at ea; change b.val ∈ [0] at eb
  have same : a = b := Fin.ext ((List.mem_singleton.mp ea).trans (List.mem_singleton.mp eb).symm)
  subst b; exact conflict 0 1 (by decide) a ha hb (by change 0 < 1 ∧ 0 < 1; decide)

end Cslib.Algorithms.Lean.IntervalSelection.Tests
