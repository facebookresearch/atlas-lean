/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on circle graphs

The verifier runs on encoded instances and certificates. Three pairwise crossing chords form a
triangle: the verifier accepts its vertices in any cyclic order, and rejects a list that repeats a
vertex, a list that misses one, and a certificate that does not decode. It rejects the same order
on three disjoint chords, which form no edge, and on two crossing chords, which are too few. Four
chords whose consecutive pairs cross form a 4-cycle: the verifier accepts it, and rejects it once
two non-consecutive chords share an endpoint.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP

open MetaMathlibExt BitstringEncoding Complexity.NPComplete CircleGraphHamiltonianCircuit

private def triangle : CircleGraphHamiltonianCircuitInstance := [(0, 3), (1, 4), (2, 5)]

example : verify (bitEncode triangle, bitEncode [0, 1, 2]) = true := by decide +kernel
example : verify (bitEncode triangle, bitEncode [2, 1, 0]) = true := by decide +kernel
example : verify (bitEncode triangle, bitEncode [0, 1, 1]) = false := by decide +kernel
example : verify (bitEncode triangle, bitEncode [0, 1]) = false := by decide +kernel
example : verify (bitEncode triangle, [true]) = false := by decide +kernel

private def apart : CircleGraphHamiltonianCircuitInstance := [(0, 1), (2, 3), (4, 5)]

example : verify (bitEncode apart, bitEncode [0, 1, 2]) = false := by decide +kernel

private def pair : CircleGraphHamiltonianCircuitInstance := [(0, 2), (1, 3)]

example : verify (bitEncode pair, bitEncode [0, 1]) = false := by decide +kernel

private def square : CircleGraphHamiltonianCircuitInstance := [(1, 5), (3, 7), (6, 9), (4, 8)]

private def squareShared : CircleGraphHamiltonianCircuitInstance :=
  [(1, 5), (3, 7), (5, 9), (4, 8)]

example : verify (bitEncode square, bitEncode [0, 1, 2, 3]) = true := by decide +kernel
example : verify (bitEncode squareShared, bitEncode [0, 1, 2, 3]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP
