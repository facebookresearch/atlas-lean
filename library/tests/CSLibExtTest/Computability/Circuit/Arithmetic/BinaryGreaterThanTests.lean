/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.Arithmetic.BinaryGreaterThan
import Mathlib.Data.Fin.VecNotation
meta import CSLibExt.Computability.Circuit.Arithmetic.BinaryGreaterThan
meta import Mathlib.Data.Fin.VecNotation

/-! # Checks on the input layout, strictness and size of the binary comparator -/

open Cslib.Circuits.Boolean

-- Drive the native evaluator with raw wires, not a numeral encoder.
#guard (binaryGreaterThan 3).eval interpretation ![true, false, false, false, true, true] 0
#guard !(binaryGreaterThan 3).eval interpretation ![false, true, true, true, false, false] 0
-- A common prefix leaves the decision to the low bit; an exact tie is rejected.
#guard (binaryGreaterThan 3).eval interpretation ![true, false, true, true, false, false] 0
#guard !(binaryGreaterThan 3).eval interpretation ![true, false, true, true, false, true] 0
-- No inputs: designate a real constant gate. A one-bit comparison needs no constant.
#guard !(binaryGreaterThan 0).eval interpretation Fin.elim0 0
#guard (binaryGreaterThan 0).size == 1
#guard (binaryGreaterThan 1).size == 2
#guard (binaryGreaterThan 4).size == 17

#print axioms size_binaryGreaterThan
#print axioms binaryGreaterThan_positive
#print axioms binaryGreaterThan_computes
