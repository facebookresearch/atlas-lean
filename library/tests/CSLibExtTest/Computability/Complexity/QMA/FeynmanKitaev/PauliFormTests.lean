/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PauliForm
public import CSLibExt.Computability.Complexity.QMA.Hardness.ZeroPadding

/-!
# Tests: Pauli expansion of the Feynman–Kitaev Hamiltonian

The label and qubit conventions are checked on concrete terms, and the exactness theorem is
instantiated on a concrete circuit.
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QMA.FeynmanKitaev.PauliForm

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
open Cslib.Complexity.Classes.QMA.LocalityReduction (toMatrix)

#print axioms pauliEmb_spread
#print axioms pauliCoeff_gaussMatrix
#print axioms embedLocal_gaussMatrix
#print axioms toMatrix_localPauliHam
#print axioms normBound_localPauliHam_le
#print axioms scaledInt_localCoeff
#print axioms toMatrix_fkPauliTerms
#print axioms toMatrix_fkPauliTerms_of_wellFormed
#print axioms valid_fkPauliTerms
#print axioms weightLE_fkPauliTerms
#print axioms length_fkPauliTerms_le
#print axioms normBound_fkPauliTerms_le
#print axioms normBound_fkPauliTerms_le_of_wellFormed
#print axioms exists_int_coeff_fkPauliTerms

/-- `|01⟩⟨01| = (I + Z) ⊗ (I - Z) / 4` at qubits `5, 6`: coordinate `0` is qubit `5`. -/
example : localPauliHam ![5, 6] (outerG ![0, 1] ![0, 1]) =
    [(1 / 4, []), (1 / 4, [(5, .Z)]), (-1 / 4, [(6, .Z)]), (-1 / 4, [(5, .Z), (6, .Z)])] := by
  decide +kernel

/-- `|1⟩⟨0| + |0⟩⟨1| = X` and `-i|1⟩⟨0| + i|0⟩⟨1| = Y` on one qubit. -/
example : localPauliHam ![3] (addG (outerG ![1] ![0]) (outerG ![0] ![1])) = [(1, [(3, .X)])] := by
  decide +kernel

/-- The encoded zero entry. -/
abbrev z0 : RatEnc × RatEnc := Hardness.zeroEntry

/-- The encoded entry `1`. -/
def o1 : RatEnc × RatEnc := ((false, 1, 1), (false, 0, 1))

/-- The identity gate on qubits `0` and `1`. -/
def idGate : QGate :=
  (0, 1, [o1, z0, z0, z0, z0, o1, z0, z0, z0, z0, o1, z0, z0, z0, z0, o1])

/-- With one identity gate, the propagation term on the clock qubit `2` is `(I - X) / 2`. -/
example : propPauli 2 [idGate] = [(1 / 2, []), (-1 / 2, [(2, .X)])] := by
  decide +kernel

/-- Two input terms, one output term, no clock term and one propagation term: `4 + 4 + 4 + 2`
strings. -/
example : (fkPauliTerms [true, false] 0 0 [idGate]).length = 14 := by
  decide +kernel

/-- The exactness theorem applies to this circuit. -/
example : toMatrix ([true, false].length + 0 + 0 + [idGate].length)
    (fkPauliTerms [true, false] 0 0 [idGate]) = fkHamiltonian [true, false] 0 0 [idGate] :=
  toMatrix_fkPauliTerms (by decide) (by decide)

end CslibTest.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
