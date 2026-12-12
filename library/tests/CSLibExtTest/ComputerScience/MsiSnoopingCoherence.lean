/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.ComputerScience.MsiSnoopingCoherence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# MSI snooping execution tests

The two-core fixture exercises Modified ownership transfer with stale memory,
GetS downgrade, Shared retention and eviction, PutM writeback, and local hits
in the final epoch. The examples apply
`CSLibExt.CacheCoherence.msi_snooping_maintains_coherence` and its load-correctness
conclusion to this execution.
-/

namespace CSLibExtTest.ComputerScience.MsiSnoopingCoherence

open CSLibExt.CacheCoherence

private def trace : MsiTrace 2 ℕ where
  length := 8
  state j c := match j with
    | 1 | 8 => if c = 0 then .modified else .invalid
    | 2 | 6 => if c = 1 then .modified else .invalid
    | 3 | 4 => .shared
    | 5 => if c = 1 then .shared else .invalid
    | _ => .invalid
  cached j c := match j with
    | 1 => if c = 0 then some 7 else none
    | 2 => if c = 1 then some 13 else none
    | 3 | 4 => some 23
    | 5 | 6 => if c = 1 then some 23 else none
    | 8 => if c = 0 then some 31 else none
    | _ => none
  mem j := match j with
    | 0 | 1 | 2 => 7
    | 3 | 4 | 5 | 6 => 23
    | _ => 31
  req j := match j with
    | 1 | 4 | 5 | 6 => 1
    | _ => 0
  kind j := match j with
    | 2 | 3 | 4 => .getS
    | 6 => .putM
    | _ => .getM
  busData j := match j with
    | 0 => 7
    | 1 => 13
    | 2 | 3 | 4 | 5 => 23
    | _ => 31
  localOps j := match j with
    | 1 => [.store 0 13, .load 0 13]
    | 2 => [.store 1 23, .load 1 23]
    | 3 | 4 => [.load 0 23, .load 1 23]
    | 5 => [.load 1 23]
    | 6 => [.store 1 31, .load 1 31]
    | 8 => [.load 0 31, .store 0 41, .load 0 41]
    | _ => []

private theorem trace_valid : trace.Valid 7 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; rfl
  · intro c; rfl
  · intro j hj c
    change j ≤ 8 at hj
    interval_cases j <;> fin_cases c <;> decide
  · intro j hj
    change j ≤ 8 at hj
    interval_cases j <;>
      simp [MsiTrace.LocalValid, MsiTrace.LocalExec, MsiTrace.applyLocalOp, trace]
  · intro j hj
    change j < 8 at hj
    interval_cases j <;>
      simp [MsiTrace.StepValid, MsiTrace.localEnd, MsiTrace.applyLocalOp, trace,
        Function.update_apply]

example : Epoch.CoherentHistory 7 trace.epochs ∧
    (∀ j, j ≤ trace.length → ∀ w, trace.state j w = .modified →
      ∀ c, c ≠ w → trace.state j c = .invalid) ∧
    ∀ j, j ≤ trace.length → MsiTrace.ScansOk (trace.localOps j)
      (trace.lastWriteBefore 7 j) :=
  msi_snooping_maintains_coherence trace 7 trace_valid

example : trace.mem 2 = 7 ∧ trace.cached 2 1 = some 13 ∧
    trace.state 2 0 = .invalid ∧ trace.state 2 1 = .modified ∧
    trace.mem 3 = 23 ∧ trace.cached 3 0 = some 23 ∧ trace.cached 3 1 = some 23 ∧
    trace.state 4 1 = .shared ∧ trace.state 5 0 = .invalid ∧ trace.mem 7 = 31 := by
  decide

example : trace.lastWriteBefore 7 2 = 13 ∧ trace.lastWriteBefore 7 3 = 23 ∧
    trace.lastWriteBefore 7 7 = 31 ∧ trace.lastWriteBefore 7 8 = 31 := by
  decide

example : MsiTrace.ScansOk (trace.localOps 8) 31 := by
  have h := (msi_snooping_maintains_coherence trace 7 trace_valid).2.2 8 (by decide)
  have hv : trace.lastWriteBefore 7 8 = 31 := by decide
  simpa only [hv] using h

example {first last : ℕ}
    (hv : ({ trace with localOps := fun j => if j = 8 then
      [.load 0 first, .store 0 41, .load 0 last] else trace.localOps j }).Valid 7) :
    first = 31 ∧ last = 41 := by
  let t : MsiTrace 2 ℕ := {trace with localOps := fun j => if j = 8 then
    [.load 0 first, .store 0 41, .load 0 last] else trace.localOps j}
  have h := (msi_snooping_maintains_coherence t 7 hv).2.2 8 (by change 8 ≤ 8; decide)
  have hlast : t.lastWriteBefore 7 8 = 31 := by rfl
  change MsiTrace.ScansOk [.load (0 : Fin 2) first, .store 0 41, .load 0 last]
    (t.lastWriteBefore 7 8) at h
  rw [hlast] at h
  exact ⟨h.1, h.2.1⟩

example : ¬ MsiTrace.LocalExec (trace.state 2) (trace.cached 2)
    [.load 1 7] := by
  simp [MsiTrace.LocalExec, trace]

end CSLibExtTest.ComputerScience.MsiSnoopingCoherence
