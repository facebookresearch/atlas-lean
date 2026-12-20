/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSixMemNP

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS (undirected, parts of size at least 6) belongs to NP: tests

The tests run the check on the cube graph `Q₃`. Its Hamiltonian circuit along a Gray code passes.
Its two opposite faces cover every vertex along edges of the cube, but by cycles of length four, and
fail, as do an image list that misses a vertex and a vertex list out of order. The raw check reads
numbers by their values: it passes on a raw certificate that writes one image in a noncanonical
way, and it fails on a raw cube whose edge list repeats an edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSixMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix

-- The cube graph `Q₃`: the vertices `0, …, 7`, two of them joined when their binary digits differ
-- in exactly one place. The edges are grouped by the digit they change, and each is written with
-- its larger endpoint first.
private abbrev cube : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance :=
  (8, [(1, 0), (3, 2), (5, 4), (7, 6), (2, 0), (3, 1), (6, 4), (7, 5), (4, 0), (5, 1), (6, 2),
    (7, 3)])

-- Four certificates and their verdicts. The circuit `0 1 3 2 6 7 5 4` passes; the faces `0 1 3 2`
-- and `4 5 7 6` return to each vertex after four steps; the image list `1 3 6 2 0 4 7 4` misses the
-- vertex `5`; and the vertex list `0 1 2 3 4 5 7 6` is not in increasing order.
example : [([0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 6, 2, 0, 4, 7, 5]),
    ([0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 0, 2, 5, 7, 4, 6]),
    ([0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 6, 2, 0, 4, 7, 4]),
    ([0, 1, 2, 3, 4, 5, 7, 6], [1, 3, 6, 2, 0, 4, 7, 5])].map (check cube) =
      [true, false, false, false] := by
  decide

-- The certificate of the circuit with its last image `5` written `[true, false]`, a code that
-- decodes to `5` like the canonical code `[true, false, true]`.
private def rawCircuit : List Bool :=
  delimit (bitEncode ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ)) ++
    (bitEncode ([1, 3, 6, 2, 0, 4, 7] : List ℕ) ++ delimit [true, false])

-- It differs from the canonical encoding of the certificate but decodes to the same certificate,
-- and the raw check passes on it.
example : rawCircuit ≠
      bitEncode (([0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 6, 2, 0, 4, 7, 5]) : List ℕ × List ℕ) ∧
    bitDecode (α := List ℕ × List ℕ) rawCircuit =
      some ([0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 6, 2, 0, 4, 7, 5]) ∧
    checkRaw (bitEncode cube) rawCircuit = true := by
  decide +kernel

-- The cube with the edge `10` listed twice is malformed: the raw check fails on it, even with the
-- canonical certificate of the circuit.
example : checkRaw
    (bitEncode ((8, [(1, 0), (1, 0), (3, 2), (5, 4), (7, 6), (2, 0), (3, 1), (6, 4), (7, 5),
      (4, 0), (5, 1), (6, 2), (7, 3)]) : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance))
    (bitEncode (([0, 1, 2, 3, 4, 5, 6, 7], [1, 3, 6, 2, 0, 4, 7, 5]) : List ℕ × List ℕ)) =
      false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSixMemNP
