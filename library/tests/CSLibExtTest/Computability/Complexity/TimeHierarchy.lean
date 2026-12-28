/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.TimeHierarchy
import CSLibExt.Computability.Complexity.TimeHierarchy.BlockInterpreter
import CSLibExt.Computability.Complexity.TimeHierarchy.Clock

open MetaMathlibExt.BitstringEncoding (delimit)
open Cslib.Turing.MultiTapeTM
open MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy

example : ∃ L : Set (List Bool), L ∈ DTIME (fun n => n ^ 2) ∧ L ∉ DTIME (fun n => n) :=
  time_hierarchy

-- Affine time bounds permit the inclusion at zero length; the same language refutes the converse.
example : DTIME (fun n => n) ⊂ DTIME (fun n => n ^ 2) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨DTIME_mono 1 0 ?_, ?_⟩
  · intro n
    cases n <;> simp [pow_two, Nat.succ_mul]
  · intro eq
    obtain ⟨L, hq, hl⟩ := time_hierarchy
    exact hl (eq ▸ hq)

-- A one-step halt at the cutoff returns the final register, not the timeout bit.
example (b : Bool) :
    let p : Unit → Turing.TM2.Stmt (fun _ : Unit => Bool) Unit Bool := fun _ => .halt
    [false] ∈ (Clock.compileClock p () b ()).language ↔ b = true := by
  intro p
  exact (Clock.compileClock p () b ()).on_halt [false] _
    ((MetaMathlibExt.TM2Program.Run.single rfl).le (by decide)) rfl

-- Empty, unsplit, and truncated segments retain separate delimiters on both output streams.
example :
    let fields := [(0, [true]), (3, []), (1, [false, true])]
    Host.heads fields = delimit [] ++ delimit [] ++ delimit [false] ∧
    Host.tails fields = delimit [true] ++ delimit [] ++ delimit [true] := by
  decide

-- The join consumes the replacement prefix, not the prefix that was split off.
example : Host.joined [([false], [true]), ([], [])] =
    delimit [false, true] ++ delimit [] := by
  decide
