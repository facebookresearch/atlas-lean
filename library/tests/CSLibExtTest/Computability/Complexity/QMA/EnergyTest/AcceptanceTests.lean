/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.EnergyTest.Acceptance

/-!
# Tests: the label-controlled energy test
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA.EnergyTest

#print axioms acceptProb_energyTestCircuit
#print axioms energyTestCircuit_wellFormed
#print axioms energyTestCircuit_length_le
#print axioms countP_cmpMatch
#print axioms applyCircuit_pcnotGates
#print axioms applyCircuit_selectGates_branchState
#print axioms applyCircuit_prepGates

/-- The weight `3` on two bits: the values `0, 1, 2` match exactly one comparison pattern and
the value `3` matches none. -/
example : (cmpLevels 2 3).countP (fun j => decide (CmpMatch 2 3 j 1)) = 1 := by decide

example : (cmpLevels 2 3).countP (fun j => decide (CmpMatch 2 3 j 3)) = 0 := by decide

/-- The full weight `2 ^ R` selects every value through the empty pattern at level `R`. -/
example : (cmpLevels 2 4).countP (fun j => decide (CmpMatch 2 4 j 3)) = 1 := by decide

/-- One test `X ⊗ Z` with weight `1` on the work qubits `0` and `3` of a four-qubit work
register (answer qubit `1`, flag qubit `2`, no pool), one weight bit and no label bits: the
acceptance identity specializes to `1/2 - (1/2) (1/2) ⟨ψ|X₀ Z₃|ψ⟩`. -/
example (ψ : Fin (2 ^ 4) → ℂ) (hψ1 : sqNorm ψ = 1)
    (hψ : ∀ s : Fin (2 ^ 4), (∃ q ∈ [1, 2], qBit q s.val = 1) → ψ s = 0) :
    acceptProb (applyCircuit (4 + (0 + (1 + 1)))
        (energyTestCircuit 4 0 1 1 2 [] [((0, 3), ((true, false), (false, true)), false, 1)])
        (tensorProd ψ (zeroState (0 + (1 + 1))))) =
      1 / 2 - (1 / (2 ^ 0 * 2 ^ 1)) * ∑ i : Fin 1,
        (PauliTest.sign ([((0, 3), ((true, false), (false, true)), false, 1)].get i) *
            (PauliTest.weight ([((0, 3), ((true, false), (false, true)), false, 1)].get i) : ℝ) /
              2) *
          pauliExpect (PauliTest.addr ([((0, 3), ((true, false), (false, true)), false, 1)].get i))
            (PauliTest.xBits ([((0, 3), ((true, false), (false, true)), false, 1)].get i))
            (PauliTest.zBits ([((0, 3), ((true, false), (false, true)), false, 1)].get i)) ψ :=
  acceptProb_energyTestCircuit
    ⟨by decide, by decide, by decide, by decide, by simp, by decide, by decide⟩ _
    (by
      intro T hT
      simp only [List.mem_singleton] at hT
      subst hT
      unfold TestOK PauliTest.weight
      decide)
    (by decide) ψ hψ1 hψ

end Cslib.Complexity.Classes.QMA.EnergyTest.Tests
