/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LineGraphHamiltonianCircuitMemNP

/-!
# Tests for the line graph check

The membership proof composes memberships: a certificate pairs a certificate of HAMILTONIAN
CIRCUIT on claw-free graphs, checked by that problem's verifier, with labels exhibiting the graph
as a line graph, checked by the new raw test, so no combined verifier exists to run. The tests run
the raw label test on real encodings of the 4-cycle, which is the line graph of a 4-cycle: the
labels by the edges of the root cycle pass, and labels that meet on a non-edge, miss on an edge,
repeat, are not increasing or are too few fail, as does a string that does not decode.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding

-- Raw labels of the vertices.
private abbrev labels (L : List (ℕ × ℕ)) : List Bool := bitEncode L

example : lineGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP :=
  lineGraphHamiltonianCircuit_mem_NP

-- The 4-cycle `0 – 1 – 2 – 3 – 0`.
private abbrev square : HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

-- The edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{0, 3}` of a root 4-cycle label the vertices.
example : rootedRaw (bitEncode square) (labels [(0, 1), (1, 2), (2, 3), (0, 3)]) = true := by
  rw [rootedRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Rooted
  decide

-- Vertices `0` and `2` are not adjacent, but their labels share `1`.
example : rootedRaw (bitEncode square) (labels [(0, 1), (1, 2), (1, 3), (0, 3)]) = false := by
  rw [Bool.eq_false_iff, ne_eq, rootedRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Rooted
  decide

-- Vertices `0` and `1` are adjacent, but their labels share nothing.
example : rootedRaw (bitEncode square) (labels [(0, 1), (2, 3), (1, 2), (0, 3)]) = false := by
  rw [Bool.eq_false_iff, ne_eq, rootedRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Rooted
  decide

-- Two vertices with the same label.
example : rootedRaw (bitEncode square) (labels [(0, 1), (1, 2), (0, 1), (0, 3)]) = false := by
  rw [Bool.eq_false_iff, ne_eq, rootedRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Rooted
  decide

-- A label listed in decreasing order, all meetings otherwise right.
example : rootedRaw (bitEncode square) (labels [(1, 0), (1, 2), (2, 3), (0, 3)]) = false := by
  decide

-- Too few labels.
example : rootedRaw (bitEncode square) (labels [(0, 1), (1, 2), (2, 3)]) = false := by
  decide

-- A string that does not decode.
example : rootedRaw (bitEncode square) [true] = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit
