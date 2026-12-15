/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.DraperAdder

/-!
# Tests: Draper's quantum Fourier-transform adder

Adding `3` to `|2⟩` on two qubits gives `|1⟩`; the phase `e^{2πi · 5 / 8}` on three qubits is
`R_3 R_1`, one rotation for each bit of `5 = 101₂`; the two-register adder on `2 + 2` qubits has
the three rotations `R_2`, `R_1`, `R_1`; and the banded transform with `kmax = 1` keeps only the
Hadamard gates and the swap, and moves the adder of `5` on three qubits by at most `6π`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open scoped Matrix Kronecker Matrix.Norms.L2Operator

-- Adding the constant `3` to `|2⟩` on two qubits: `(2 + 3) mod 4 = 1`.
example : ((qftMatrix (2 ^ 2))ᴴ * draperPhaseLayer 2 3 * qftMatrix (2 ^ 2)) *ᵥ
    Pi.single (2 : Fin (2 ^ 2)) 1 = Pi.single (1 : Fin (2 ^ 2)) 1 :=
  (draper_qft_phase_adder 2).1 3 2

-- The bits of `5 = 101₂` below `3` that are `1` are `0` and `2`, giving `R_3` and `R_1`.
example : ((List.range 3).filter fun l => decide (qBit l 5 = 1)) = [0, 2] := by decide

example : Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * (5 : ℕ) / 2 ^ (3 - 0))] =
    Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I / 2 ^ (3 - 0 - 0))] *
      Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I / 2 ^ (3 - 0 - 2))] := by
  have h := ((draper_qft_phase_adder 3).2.1 5 0).1
  have hl : ((List.range (3 - 0)).filter fun l => decide (qBit l 5 = 1)) = [0, 2] := by decide
  rw [hl] at h
  simpa using h

-- The two-register adder on `2 + 2` qubits: `R_2` and `R_1` onto the first Fourier qubit, `R_1`
-- onto the second.
example : draperRegisterGates 2 =
    [QFTGate.controlledR 0 2 2, QFTGate.controlledR 1 2 1, QFTGate.controlledR 0 3 1] := by
  decide

-- Adding the registers `|3⟩|2⟩` on `2 + 2` qubits gives `|3⟩|(3 + 2) mod 4⟩ = |3⟩|1⟩`.
example : ((Matrix.reindex (qubitSplit 2 2) (qubitSplit 2 2) (1 ⊗ₖ qftMatrix (2 ^ 2)))ᴴ *
        qftCircuitMatrix (2 + 2) (draperRegisterGates 2) *
        Matrix.reindex (qubitSplit 2 2) (qubitSplit 2 2) (1 ⊗ₖ qftMatrix (2 ^ 2))) *ᵥ
      Pi.single (qubitSplit 2 2 (3, 2)) 1 = Pi.single (qubitSplit 2 2 (3, 1)) 1 :=
  (draper_qft_phase_adder 2).2.2.1.1 3 2

-- The adder of two registers on `3 + 3` qubits has `3 · 4 / 2 = 6` controlled rotations.
example : (draperRegisterGates 3).length = 6 := (draper_qft_phase_adder 3).2.2.1.2

-- With `kmax = 1` the banded transform on three qubits keeps only the Hadamard gates and the
-- swap: four gates, within `2π · 3 / 2` of the transform.
example : qftBandedGates 3 1 =
    [QFTGate.hadamard 2, QFTGate.hadamard 1, QFTGate.hadamard 0, QFTGate.swap 0 2] := by
  decide

example : ‖qftCircuitMatrix 3 (qftBandedGates 3 1) - qftMatrix (2 ^ 3)‖ ≤
    2 * Real.pi * (3 : ℕ) / 2 ^ 1 :=
  ((draper_qft_phase_adder 3).2.2.2.2.1 1).1

-- Adding `5` with these banded transforms instead of the exact ones moves the adder by at most
-- `4π · 3 / 2`.
example : ‖(qftCircuitMatrix 3 (qftBandedGates 3 1))ᴴ * draperPhaseLayer 3 5 *
        qftCircuitMatrix 3 (qftBandedGates 3 1) -
      (qftMatrix (2 ^ 3))ᴴ * draperPhaseLayer 3 5 * qftMatrix (2 ^ 3)‖ ≤
    4 * Real.pi * (3 : ℕ) / 2 ^ 1 :=
  (draper_qft_phase_adder 3).2.2.2.2.2.1 1 5

-- The exact circuit on three qubits has at most `9` gates.
example : (qftGates 3).length ≤ 3 ^ 2 := (draper_qft_phase_adder 3).2.2.2.1.2

-- With `kmax = 3` no rotation of the three-qubit circuit is dropped.
example : qftBandedGates 3 3 = qftGates 3 := by decide

end Cslib.Complexity.Classes.Tests
