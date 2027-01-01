/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NA.CounterTraceComparison

/-! # Tests for two-counter commands and integral automaton tables -/

namespace CounterTraceComparisonTest

open Cslib.Decidability Cslib.Automata.MultiDiscountedSum
open CounterTrace

private def program : List Command := [.inc 0, .branch 0 1 2, .dec 0, .halt]

example : IsMachine program := by decide

-- Neither an unconditional jump nor another test may bypass a decrement guard.
example : ¬ IsMachine [.jump 2, .branch 0 1 2, .dec 0, .halt] := by decide

example : ¬ IsMachine [.branch 1 2 1, .branch 0 1 2, .dec 0, .halt] := by decide

example : ¬ IsMachine [.branch 0 0 2, .halt] := by decide

example : ¬ IsMachine [.dec 0, .halt] := by decide

example : ¬ IsMachine [.branch 1 0 1, .dec 0, .halt] := by decide

example : ¬ ZeroHalts [] := by
  rintro ⟨t, _, h, _⟩
  simp at h

example : ZeroHalts [.halt] := ⟨_, .refl, rfl, rfl, rfl⟩

-- Reaching a halt with a nonempty register is not zero-halting.
example : ¬ ZeroHalts [.inc 0, .halt] := by
  rintro ⟨t, ht, hstop, hx, -⟩
  have inv : t.val.pc = 0 ∨ (t.val.pc = 1 ∧ 0 < t.val.regs 0) := by
    clear hstop hx
    induction ht with
    | refl => exact .inl rfl
    | tail _ h ih =>
      rcases ih with hpc | ⟨hpc, -⟩
      · simp [Step, hpc] at h
        right
        simp [h.2]
      · simp [Step, hpc] at h
  rcases inv with hpc | ⟨-, hpos⟩
  · simp [hpc] at hstop
  · exact hpos.ne' hx

-- The positive branch does not itself decrement. The following command does.
example : ZeroHalts program := by
  let v := Function.update (counterInit []).regs 0 1
  have hv : ∀ r, 2 ≤ r → v r = 0 := by
    intro r hr
    simp [v, Function.update_of_ne (show r ≠ 0 by omega), counterInit]
  let s₁ : Minsky.Configuration := ⟨⟨1, v⟩, hv⟩
  let s₂ : Minsky.Configuration := ⟨⟨2, v⟩, hv⟩
  let s₃ : Minsky.Configuration := ⟨⟨3, Function.update v 0 0⟩, by
    intro r hr
    simp only [Function.update_of_ne (show r ≠ 0 by omega), hv r hr]⟩
  have h₁ : Step program ⟨counterInit [], by simp [counterInit]⟩ s₁ :=
    ⟨show 1 < 4 by decide, rfl⟩
  have h₂ : Step program s₁ s₂ := ⟨show 2 < 4 by decide, rfl⟩
  have h₃ : Step program s₂ s₃ := ⟨show 3 < 4 by decide, Nat.zero_lt_one, rfl⟩
  exact ⟨s₃, ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃, rfl, rfl, rfl⟩

private def table : IntegralTable where
  size := 2
  initial := [0]
  edges := [((0, Encodable.encode (none : Letter 1), 1), -3, 1, 2),
    ((0, Encodable.encode (none : Letter 1), 1), 7, 0, 0)]

private def haltEdge : (table.toAutomaton (Letter 1)).Edge :=
  ⟨((0 : Fin 2), none, (1 : Fin 2)), rfl⟩

example : (table.toAutomaton (Letter 1)).weight haltEdge = -3 / 2 := by decide +kernel

example : (table.toAutomaton (Letter 1)).discount haltEdge = 4 := by decide +kernel

example : ¬ (table.toAutomaton (Letter 1)).toNA.Tr (0 : Fin 2) (some (.inr (0, none)))
    (1 : Fin 2) := by
  change false ≠ true
  decide

example : (table.toAutomaton (Letter 1)).IsIntegral := table.isIntegral _

end CounterTraceComparisonTest
