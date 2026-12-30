/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.QCMASubsetQMA

/-!
# Tests: copying a witness register

After the copy, a superposed witness is accepted with the weighted average of the acceptance
probabilities of the basis witnesses.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.QCMASubsetQMATests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QuantumGates

#print axioms exists_initState_single
#print axioms acceptProb_copyGates
#print axioms QCMAPromise.qmaPromise

/-- With one input qubit, two witness qubits and three ancilla qubits, the witness qubits `1` and
`2` are copied to the qubits `6` and `7`. -/
example : copyGates 1 2 3 = [controlledGate xGate 1 6, controlledGate xGate 2 7] := rfl

private theorem acceptProb_initState_nil (c : Fin (2 ^ 1)) :
    acceptProb (initState [] 1 0 (Pi.single c 1)) = if c = 1 then 1 else 0 := by
  have h2 : ∀ f : Fin (2 ^ (([] : List Bool).length + 1 + 0)) → ℝ, ∑ s, f s = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  unfold acceptProb
  rw [h2]
  fin_cases c <;> simp [initState, tensorProd, basisState, zeroState, qNumOf, qBit]

/-- With no input and no further gate, the witness with amplitudes `3/5` and `4i/5` is accepted
with probability `16/25`. -/
theorem acceptProb_copyGates_superposition :
    acceptProb (applyCircuit (([] : List Bool).length + 1 + (0 + 1))
      (copyGates ([] : List Bool).length 1 0 ++ [])
      (initState [] 1 (0 + 1) ![(3 / 5 : ℂ), 4 / 5 * Complex.I])) = 16 / 25 := by
  rw [acceptProb_copyGates (by simp)]
  have h2 : ∀ f : Fin (2 ^ 1) → ℝ, ∑ c, f c = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [h2]
  change Complex.normSq (3 / 5) * acceptProb (initState [] 1 0 (Pi.single 0 1)) +
    Complex.normSq (4 / 5 * Complex.I) * acceptProb (initState [] 1 0 (Pi.single 1 1)) = 16 / 25
  rw [acceptProb_initState_nil, acceptProb_initState_nil]
  norm_num [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_div, Complex.normSq_ofNat]

#print axioms acceptProb_copyGates_superposition

end Cslib.Complexity.Classes.QMA.QCMASubsetQMATests
