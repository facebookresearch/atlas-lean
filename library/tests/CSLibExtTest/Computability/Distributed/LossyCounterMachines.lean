/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.LossyCounterMachines
import Mathlib.Data.Fin.VecNotation

namespace LossyCounterMachinesTest

open Cslib Cslib.LossyCounterMachine

private def machine : LossyCounterMachine (Fin 2) 2 where
  rules := {(0, .inc 0, 1), (1, .dec 0, 0), (0, .test 0, 0)}

private def cfg (q : Fin 2) (a b : ℕ) : Config (Fin 2) 2 := (q, ![a, b])

-- The numerical order of the two locations must not enter the loss order.
example : ¬ cfg 0 0 0 ≤ cfg 1 1 1 :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) h.1

-- Increment and decrement touch only their specified counter.
private theorem inc : machine.reliable.Tr (cfg 0 0 4) (.inc 0) (cfg 1 1 4) :=
  ⟨by decide, funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩

private theorem dec : machine.reliable.Tr (cfg 1 1 4) (.dec 0) (cfg 0 0 4) :=
  ⟨by decide, by decide, funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩

example : machine.lossy.FiniteRun (fun i => if i = 1 then cfg 1 1 4 else cfg 0 0 4) 2 := by
  apply machine.lossy_finiteRun_of_reliable
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ⟨.inc 0, inc⟩
  · exact ⟨.dec 0, dec⟩

-- Lose before the increment, then lose the new unit and some of the other counter.
example : machine.toWSTS.step (cfg 0 5 7) (cfg 1 0 2) :=
  machine.lossy_mono (machine.lossy_of_reliable ⟨.inc 0, inc⟩)
    ⟨rfl, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩
    ⟨rfl, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩

-- Even with losses, a decrement cannot fire on an empty counter.
example : ¬ machine.lossy.Tr (cfg 1 0 4) (.dec 0) (cfg 0 0 4) := by
  rintro ⟨a, b, ha, h, _⟩
  exact Nat.lt_irrefl 0 (lt_of_lt_of_le h.2.1 (ha.2 0))

-- A pre-loss can enable a zero test that is disabled in the reliable semantics.
example : ¬ machine.reliable.Tr (cfg 0 3 4) (.test 0) (cfg 0 0 4) :=
  fun h => (by decide : (3 : ℕ) ≠ 0) h.2.1

private theorem test : machine.reliable.Tr (cfg 0 0 4) (.test 0) (cfg 0 0 4) :=
  ⟨by decide, rfl, rfl⟩

example : machine.lossy.Tr (cfg 0 3 4) (.test 0) (cfg 0 0 4) :=
  ⟨cfg 0 0 4, cfg 0 0 4, ⟨rfl, Fin.forall_fin_two.mpr ⟨by decide, le_rfl⟩⟩, test, le_rfl⟩

example : machine.lossy.OmegaRun (fun _ => cfg 0 0 4) :=
  machine.lossy_omegaRun_of_reliable fun _ => ⟨.test 0, test⟩

-- No rule means no lossy step, even when the counters could decrease.
example : ¬ (⟨∅⟩ : LossyCounterMachine (Fin 2) 2).toWSTS.step (cfg 0 1 1) (cfg 0 0 0) := by
  rintro ⟨op, a, b, _, h, _⟩
  exact Finset.notMem_empty _ h.1

-- Neither locations nor counters need be inhabited.
example : WSTS (Config Empty 0) := (⟨∅⟩ : LossyCounterMachine Empty 0).toWSTS

end LossyCounterMachinesTest
