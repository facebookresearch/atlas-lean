/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.ToffoliProgram

/-!
# Tests: Toffoli programs

Small programs evaluated on explicit bits: products add modulo $2$, a definition reads the wires
defined before it, and the defining equations fail when a source lies above its target.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates.ToffoliProgramTests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

#print axioms exists_perm_programGates
#print axioms runDefs_of_mem
#print axioms polyRaw_programGates

/-- Wires `0` and `1` hold `1`, the others `0`. -/
def twoOnes (q : ℕ) : ZMod 2 := if q < 2 then 1 else 0

/-- One product writes the conjunction of its two sources. -/
example : runDefs [(2, [(0, 1)])] twoOnes 2 = 1 := by decide

/-- Two equal products cancel. -/
example : runDefs [(2, [(0, 1), (0, 1)])] twoOnes 2 = 0 := by decide

/-- A definition reads the wires defined before it. -/
example : runDefs [(2, [(0, 1)]), (3, [(0, 2), (1, 2)]), (4, [(0, 2)])] twoOnes 4 = 1 := by decide

/-- A source above its target is read before it is defined, and the defining equation fails. -/
example : (runDefs [(1, [(0, 2)]), (2, [(0, 3)])] fun q => if q = 0 ∨ q = 3 then 1 else 0) 1 = 0 ∧
    (runDefs [(1, [(0, 2)]), (2, [(0, 3)])] fun q => if q = 0 ∨ q = 3 then 1 else 0) 0 *
      (runDefs [(1, [(0, 2)]), (2, [(0, 3)])] fun q => if q = 0 ∨ q = 3 then 1 else 0) 2 = 1 := by
  decide

/-- Each product takes five gates. -/
example : (programGates [(2, [(0, 1)]), (3, [(0, 2), (1, 2)])]).length = 15 := rfl

/-- On three qubits, the program with the one product of wires `0` and `1` on wire `2` maps the
basis state with bits `1, 1, 0` to the one with bits `1, 1, 1`. -/
theorem applyCircuit_programGates_and :
    applyCircuit 3 (programGates [(2, [(0, 1)])]) (Pi.single 3 1) = Pi.single 7 1 := by
  obtain ⟨σ, h, hσ⟩ := exists_perm_programGates (N := 3) (D := [(2, [(0, 1)])])
    (by simp [WireDef.Valid])
  rw [h.apply_single]
  congr 1
  refine fin_eq_of_qBit_eq fun q hq => wireBits_eq_iff.mp ?_
  rw [hσ]
  revert q
  decide

#print axioms applyCircuit_programGates_and

end Cslib.Complexity.Classes.QuantumGates.ToffoliProgramTests
