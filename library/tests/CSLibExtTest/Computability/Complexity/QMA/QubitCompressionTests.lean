/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.QubitCompression

/-!
# Tests: compressing a 2-local Hamiltonian instance to its touched qubits
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QMA

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms localTermValid_compressInstance
#print axioms compressInstance_fst_le_two_mul
#print axioms compressInstance_fst_le
#print axioms groundEnergy_compressInstance
#print axioms groundEnergy_hamiltonian_nil

/-- Touched qubits `3 < 7 < 1000000` become `0 < 1 < 2`; entry lists are kept. -/
example : compressInstance [(3, 7, []), (7, 1000000, [((false, 1, 2), (false, 0, 1))])] =
    (3, [(0, 1, []), (1, 2, [((false, 1, 2), (false, 0, 1))])]) := rfl

/-- The relabeling follows the order of the qubits, not the order of the terms. -/
example : compressInstance [(5, 9, []), (1, 5, [])] = (3, [(1, 2, []), (0, 1, [])]) := rfl

end CslibTest.Complexity.Classes.QMA
