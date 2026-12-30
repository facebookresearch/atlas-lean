/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.DalLagoAccattoli
import Mathlib.Data.Fintype.EquivFin

/-! Examples and checks for `CSLibExt.Computability.Machines.DalLagoAccattoli`.

Two machines over the symbols `Bool` with states `Fin 2`, `0` initial and `1` final: one rewrites
the scanned symbol and stops, so it computes the identity in time `1`; the other moves right once
and stops, so it computes `List.tail` in time `1`. -/

namespace CSLibExtTest.Computability.Machines.DalLagoAccattoli

open Cslib.Computability.Machines.DalLagoAccattoli
open Cslib.Computability.Machines.DalLagoAccattoli.Machine

/-- The machine that rewrites the scanned symbol in place and stops. -/
private def stayMachine : Machine Bool (Fin 2) where
  init := 0
  final := 1
  transition q a := if q = 1 then none else some (1, a, .stay)
  transition_isSome_iff q a := by split_ifs with h <;> simp [h]

/-- The machine that moves one cell to the right and stops. -/
private def rightMachine : Machine Bool (Fin 2) where
  init := 0
  final := 1
  transition q a := if q = 1 then none else some (1, a, .right)
  transition_isSome_iff q a := by split_ifs with h <;> simp [h]

/-- One step of `stayMachine` from the initial configuration keeps the tape and reaches the final
state. -/
private theorem stayMachine_stepN_one (s : List Bool) :
    stayMachine.stepN 1 (stayMachine.initConfig s) = some ⟨[], none, s.map some, 1⟩ := by
  rw [stepN_succ, initConfig_eq, step_eq_some stayMachine _ (q' := 1) (b := none) (d := .stay) rfl,
    Option.bind_some, stepN_zero, Config.move_stay]

/-- `stayMachine` computes the identity in time `1`. -/
example : stayMachine.ComputesInTime id fun _ => 1 := by
  rw [computesInTime_iff]
  intro s
  exact ⟨_, stayMachine_stepN_one s, (isFinalFor_iff _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- `stayMachine` computes the identity in time `1` and space $n + 1$: its two configurations
record the input and the cell under the head. -/
example : stayMachine.ComputesInTimeSpace id (fun _ => 1) fun n => n + 1 := by
  rw [computesInTimeSpace_iff]
  intro s
  refine ⟨1, le_rfl, _, stayMachine_stepN_one s, (isFinalFor_iff _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  intro k hk D hD
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · rw [stepN_zero, initConfig_eq, Option.some_inj] at hD
    subst hD
    rw [Config.size_eq]
    simp only [List.length_nil, List.length_map]
    omega
  · rw [stayMachine_stepN_one, Option.some_inj] at hD
    subst hD
    rw [Config.size_eq]
    simp only [List.length_nil, List.length_map]
    omega

/-- `rightMachine` computes `List.tail` in time `1`: on a nonempty input the head moves onto the
first input symbol, and on the empty input onto a fresh blank. -/
example : rightMachine.ComputesInTime List.tail fun _ => 1 := by
  rw [computesInTime_iff]
  intro s
  rw [stepN_succ, initConfig_eq,
    step_eq_some rightMachine _ (q' := 1) (b := none) (d := .right) rfl, Option.bind_some,
    stepN_zero]
  cases s with
  | nil =>
    rw [List.map_nil, Config.move_right_nil]
    exact ⟨_, rfl, (isFinalFor_iff _ _ _).mpr ⟨rfl, rfl⟩⟩
  | cons c v =>
    rw [List.map_cons, Config.move_right_cons]
    exact ⟨_, rfl, (isFinalFor_iff _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- A configuration in the final state has no successor. -/
example (C : Config Bool (Fin 2)) (hC : C.state = 1) : stayMachine.step C = none :=
  (step_eq_none_iff _ _).mpr hC

end CSLibExtTest.Computability.Machines.DalLagoAccattoli
