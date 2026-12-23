/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP
import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.Preparation
import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.StraightLine

/-!
# Tests for the inclusion of BPP in BQP

The inclusion uses the canonical bounded-error classes. The examples check distinct and repeated
NAND operands, and verify that on empty input with clean ancillas, no coins leave the initial
state unchanged while one exact coin on the output qubit has acceptance probability `1 / 2`.
-/

open Cslib.Complexity.Classes

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP.Tests

-- The promoted declaration works with the canonical, unmodified classes.
example : BPP ⊆ BQP := bpp_subset_bqp

-- A repeated source denotes NOT, not an invalid Toffoli with coincident controls.
example : (Nand.emit 1 [(0, 0)]).length = 2 := rfl
example : (Nand.emit 2 [(0, 1)]).length = 6 := rfl
example (b : Bool) : Nand.evalTape 1 [(0, 0)] (fun _ => b) 1 = !b := by
  simp [Nand.evalTape]

-- With an empty input and no coins, preparation leaves the all-zero basis vector unchanged.
example : applyCircuit 2 (Simulation.prepare 1 0 0) (bqpInitState [] 2) =
    Simulation.ket (bqpInitIndex [] 2) := Simulation.init_ket [] 2

-- The two outcomes of the exact rational coin have the same weight despite their different phases.
example (b : Fin 2) : Complex.normSq (QuantumGates.complexOfGRatMatrix QuantumGates.vGate b 0) =
    (1 : ℝ) / 2 := Simulation.coin_weight b

-- The Born probability for a physical coin gate on a clean output qubit, with no input bits.
open QuantumGates in
example : acceptProb (applyGate 2 (embeddedGate vGate 0 1) (bqpInitState [] 2)) = 1 / 2 := by
  let s := bqpInitIndex [] 2
  have hw := embeddedGate_wellFormed vGate vGate_unitary
    (by decide : (0 : ℕ) ≠ 1) (by decide : 0 < 2) (by decide : 1 < 2)
  have hi : Function.Injective (fun b => setQBit 2 0 b s) := by
    intro b c h
    simpa only [qBit_setQBit_self (by decide : 0 < 2)] using
      congrArg (fun u : Simulation.Basis 2 => qBit 0 u.val) h
  rw [Simulation.init_ket, Simulation.on_ket (by decide : 0 < 2) hw,
    Simulation.measure_ket_sum _ hi]
  have hzero := Simulation.init_high [] 2 0 (by decide)
  simp [qBit_setQBit_self (by decide : 0 < 2), hzero, Simulation.coin_weight, s]

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP.Tests
