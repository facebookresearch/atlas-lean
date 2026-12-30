/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QuantumGates.ExactToffoliGates

/-!
# Tests for the Gaussian-rational gates of the exact Toffoli decomposition

* CNOT, with qubit `2` as control and qubit `0` as target, is the matrix of a well-formed encoded
  gate on three qubits.
-/

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open scoped Kronecker

example : ∃ e : List (RatEnc × RatEnc), e.length = 16 ∧
    matrixOfEntries e = 1 ⊗ₖ !![1, 0; 0, 0] + !![0, 1; 1, 0] ⊗ₖ !![0, 0; 0, 1] ∧
      QGateWellFormed 3 (0, 2, e) :=
  ((gaussianRational_exactToffoliGates.2.1 !![0, 1; 1, 0] (by simp)).2.2 _
    (by simp)).2.2 3 0 2 (by decide) (by decide)
