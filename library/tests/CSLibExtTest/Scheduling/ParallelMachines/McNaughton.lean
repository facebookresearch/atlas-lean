/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum

import CSLibExt.Scheduling.ParallelMachines.McNaughton
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Scheduling.ParallelMachines.McNaughton
meta import Mathlib.Algebra.Order.Field.Rat

/-! Rational finish times, malformed inputs, empty schedules, and a dominating long job. -/

namespace Cslib.Scheduling.McNaughton.TestsSolve

private def check : IO Unit := do
  let some (t,s) := checked (#v[1,1,1] : Vector ℚ 3) 2 | throw (IO.userError "valid input rejected")
  unless t == 3/2 && makespan s == 3/2 && (splitJobs s).card == 1 do throw (IO.userError "rounded")
  let p : Vector ℚ 3 := #v[7/2,0,1/2]
  unless (checked p 3).map Prod.fst == some (7/2) do throw (IO.userError "long-job lower bound")
  unless (checked (#v[] : Vector ℚ 0) 4).map Prod.fst == some 0 do throw (IO.userError "empty")
  unless (checked p 0).isNone && (checked (#v[-1] : Vector ℚ 1) 2).isNone do
    throw (IO.userError "unchecked input")
  let (t0,s0) := solve (fun _ : Fin 1 => (1 : ℚ)) 0
  unless t0 == 1 && makespan s0 == 0 do throw (IO.userError "raw zero-machine result")
  let narrow := wrap (fun _ : Fin 1 => (2 : ℚ)) 2 1
  unless (⟨0,0,0,1⟩ : Piece 1 2 ℚ) ∈ narrow && (⟨0,1,0,1⟩ : Piece 1 2 ℚ) ∈ narrow do
    throw (IO.userError "raw wrap can run one job twice at the same time")
#eval check

-- A finite preemptive plan meets a rational deadline strictly below two time units.
example : ∃ S : Finset (Piece 3 2 ℚ), ValidAt (fun _ => 1) S (3/2) :=
  (deadline_iff _ (by decide) (by decide) _).mpr (by norm_num [horizon,longest,List.ofFn_succ])

-- Achieving that same deadline without migration/preemption is impossible.
example (S : Finset (Piece 3 2 ℚ)) (v : ValidAt (fun _ => (1 : ℚ)) S (3/2)) :
    (splitJobs S).Nonempty := by
  by_contra! empty
  have h := long_unsplit_le v
  rw [empty] at h
  norm_num at h

end Cslib.Scheduling.McNaughton.TestsSolve
