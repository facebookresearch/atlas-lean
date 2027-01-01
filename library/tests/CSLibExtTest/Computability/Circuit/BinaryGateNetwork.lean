/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Circuit.BinaryGateNetwork

/-! # Dependence and stability in small binary gate networks -/

namespace CSLibExtTest.Computability.Circuit.BinaryGateNetwork

open Cslib.Circuits

-- The single gate negates its own output and ignores the input with the same index.
private def inverter : BinaryGateNetwork 1 1 where
  inputs_pos := by decide
  gates_pos := by decide
  excitation i x := !(x.2 i)

example : (Wire.gate 0, 0) ∈ inverter.edges :=
  ⟨fun _ => false, fun _ => false, by decide⟩

example : (Wire.input 0, 0) ∉ inverter.edges := by
  rintro ⟨_, _, h⟩
  exact h rfl

example (a b : Fin 1 → Bool) : ¬ inverter.Stable (a, b) := by
  intro h
  have he := congrFun ((inverter.stable_iff_isFixedPt a b).mp h) 0
  simp [inverter] at he

-- Gate zero copies the input and gate one copies gate zero.
private def chain : BinaryGateNetwork 1 2 where
  inputs_pos := by decide
  gates_pos := by decide
  excitation i x := if i = 0 then x.1 0 else x.2 0

example : (Wire.input 0, 0) ∈ chain.edges :=
  ⟨fun _ => false, MetaMathlibExt.isBoolFunNondegenerateOn_proj 0⟩

example : (Wire.gate 0, 1) ∈ chain.edges :=
  ⟨fun _ => false, MetaMathlibExt.isBoolFunNondegenerateOn_proj 0⟩

example : (Wire.gate 1, 0) ∉ chain.edges := by
  rintro ⟨_, _, h⟩
  exact h rfl

example : chain.unstable (fun _ => true, fun _ => false) = {0} := by
  ext i
  simp [BinaryGateNetwork.unstable, chain]

example : chain.Stable (fun _ => true, fun _ => true) := by
  rw [chain.stable_iff_isFixedPt]
  funext i
  simp [chain]

end CSLibExtTest.Computability.Circuit.BinaryGateNetwork
