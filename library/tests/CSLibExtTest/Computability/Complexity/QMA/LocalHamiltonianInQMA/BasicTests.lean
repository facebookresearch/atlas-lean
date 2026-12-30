/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Thresholds

/-!
# Tests: the QMA verifier for the 2-local Hamiltonian problem
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA.LocalHamiltonian

#print axioms localHam_qmaPromiseWith
#print axioms lhGates_spec
#print axioms lhGates_complete
#print axioms lhGates_sound
#print axioms acceptProb_lhCircuit
#print axioms lhCompleteness_polyTime
#print axioms lhSoundness_polyTime

/-- The empty input does not decode, so it gets no gates. -/
example : lhGates [] = [] := rfl

/-- At input length `0` the thresholds are `1/2 ± 1/48`. -/
example : lhCompleteness 0 = 1 / 2 + 1 / 48 := by
  norm_num [lhCompleteness, labelBound]

example : lhSoundness 0 = 1 / 2 - 1 / 48 := by
  norm_num [lhSoundness, labelBound]

/-- The sixteen Pauli labels. -/
example : pauliLabels.length = 16 := rfl

/-- A test at the witness qubits `0` and `1` keeps its label and caps its weight at `2 ^ R`. -/
example (c : ℚ) : (coeffTest 3 0 1 ((true, false), (false, true)) c).2.2.2 ≤ 2 ^ 3 :=
  min_le_right _ _

/-- The gap between the thresholds is the inverse of the gap polynomial. -/
example (n : ℕ) :
    ((lhCompleteness n : ℚ) : ℝ) - ((lhSoundness n : ℚ) : ℝ) = 1 / ((gapPoly.eval n : ℕ) : ℝ) :=
  lhCompleteness_sub_lhSoundness n

end Cslib.Complexity.Classes.QMA.LocalHamiltonian.Tests
