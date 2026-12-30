/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.Garbling.YaoSimulatedTables
import Mathlib.Data.Fin.VecNotation

/-! Tests for Yao's simulated tables: the active and inactive slots, the gate numbering, and
decoding on a small circuit. -/

namespace Cslib.Crypto.ProjectiveGarbling.YaoSimulation.Tests

open Cslib.Circuits PointAndPermute

variable {κ : ℕ} (H : List Bool → Fin (κ + 1) → Bool)
  (encGate : (Fin κ → Bool) → (Fin κ → Bool) → ℕ → List Bool)
  (encOut : (Fin κ → Bool) → ℕ → List Bool)

-- The active slot `(p_a, p_b)` holds `H(k_a, k_b, i) ⊕ L_c`.
example (i : ℕ) (J : Bool → Bool → Fin (κ + 1) → Bool) (la lb lc : (Fin κ → Bool) × Bool) :
    (simGate H encGate i J la lb lc).2 la.2 lb.2 =
      fun t => H (encGate la.1 lb.1 i) t ^^ tokenBits lc t := by
  simp [simGate]

-- Any other slot holds the arbitrary entry.
example (i : ℕ) (J : Bool → Bool → Fin (κ + 1) → Bool) (la lb lc : (Fin κ → Bool) × Bool)
    (β : Bool) : (simGate H encGate i J la lb lc).2 (!la.2) β = J (!la.2) β := by
  simp [simGate]

private abbrev basis := binaryBasis (Bool → Bool → Bool)

private def line {g : ℕ} (f : Bool → Bool → Bool) (left right : Wire 2 g) : Line basis 2 g :=
  ⟨f, fun i => if i.val = 0 then left else right⟩

-- Two gates, the second reading the first: AND of the inputs, then OR with the first input.
private def prog : Program basis 2 2 :=
  (Program.gate .empty (line (· && ·) (.input 0) (.input 1))).gate
    (line (· || ·) (.gate 0) (.input 0))

-- The gates are numbered `1, 2` in order.
example (si : Fin 2 → (Fin κ → Bool) × Bool) (sg : Fin 2 → (Fin κ → Bool) × Bool)
    (J : Fin 2 → Bool → Bool → Fin (κ + 1) → Bool) :
    match simProgram H encGate si prog sg J with
    | .gate (.gate .empty l₀) l₁ => [l₀.op.1, l₁.op.1] = [1, 2]
    | _ => False := by
  simp [simProgram, prog, simGate]

-- The circuit outputs: the second gate, then the first.
private def outs : Fin 2 → Fin 2 := ![1, 0]

-- With the outputs on both gates, decoding returns the prescribed bits, whatever the labels,
-- `H` and inactive entries.
example (si : Fin 2 → (Fin κ → Bool) × Bool) (sg : Fin 2 → (Fin κ → Bool) × Bool)
    (z : Fin 2 → Bool) (J : Fin 2 → Bool → Bool → Fin (κ + 1) → Bool)
    (J' : Fin 2 → Bool → Bool) :
    (fun r : Fin 2 => decodeOutput H encOut (outs r) (decodeTable H encOut sg z J' (outs r))
      ((simProgram H encGate si prog sg J).trace (simEvalGate H encGate) si
        (.gate (outs r)))) = ![z 1, z 0] := by
  rw [(yao_simulated_tables_decode H encGate encOut prog outs si sg z J J').2]
  funext r
  fin_cases r <;> rfl

end Cslib.Crypto.ProjectiveGarbling.YaoSimulation.Tests
