/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChordalEdgeDeletionMemNP

/-!
# Tests for the NP verifier of CHORDAL EDGE DELETION

The instances are the cycle `0 – 1 – 2 – 3 – 0` with a bound. The verifier of NP membership runs on
the encoded instance and an encoded certificate. The certificate `good` deletes the edge `0 – 1`,
which leaves the path `1 – 2 – 3 – 0`, and gives one row for each vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion

open MetaMathlibExt BitstringEncoding

private abbrev edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 3)]

private abbrev cycle (k : ℕ) : ChordalEdgeDeletionInstance := (4, edges, k)

-- The rows of `good`: vertex, labels of vertices away from it and its neighbors, and the labels
-- touched by its neighbors.
private abbrev goodRows : List VertexRow :=
  [(0, [(1, 0), (2, 0)], [(3, 0)]), (1, [(0, 0), (3, 0)], [(2, 0)]), (2, [(0, 0)], [(3, 0)]),
    (3, [(1, 0)], [(2, 0)])]

private abbrev good : Witness := (edges, [(0, 1)], goodRows)

-- With bound `1` the one deletion meets the bound exactly, and the certificate is accepted.
private theorem accepted : verifier (bitEncode (cycle 1), bitEncode good) = true := by
  decide +kernel

-- The accepted certificate gives a well-formed instance made chordal within the bound.
example : WellFormed (cycle 1) ∧ ChordalEdgeDeletionFeasible (cycle 1) := by
  have hd : bitDecode (α := ChordalEdgeDeletionInstance × Witness)
      (delimit (bitEncode (cycle 1)) ++ bitEncode good) = some (cycle 1, good) :=
    bitDecode_bitEncode (cycle 1, good)
  have hc : checks (delimit (bitEncode (cycle 1)) ++ bitEncode good) = true := by
    simpa [verifier, hd] using accepted
  exact sound ((checks_iff hd).mp hc)

-- With bound `0` the same certificate is rejected.
example : verifier (bitEncode (cycle 0), bitEncode good) = false := by
  decide +kernel

-- Without a deletion, the neighbors `1` and `3` of `0` are listed with the label of `2`, which
-- touches both, although they are not adjacent: only the clique check rejects these rows.
private abbrev cycleRows : List VertexRow :=
  [(0, [(2, 0)], [(1, 0), (3, 0)]), (1, [(3, 0)], [(0, 0), (2, 0)]),
    (2, [(0, 0)], [(1, 0), (3, 0)]), (3, [(1, 0)], [(0, 0), (2, 0)])]

example : rowsCover edges [] cycleRows = true ∧
    (cycleRows.all fun r => labelsOk edges [] r && touchesOk edges [] r) = true ∧
    cliquesOk edges [] (0, [(2, 0)], [(1, 0), (3, 0)]) = false := by
  decide +kernel

example : verifier (bitEncode (cycle 0), bitEncode ((edges, [], cycleRows) : Witness)) = false := by
  decide +kernel

-- Labels that differ along the kept edge `1 – 2`, away from `0` and its neighbors, are rejected:
-- only the label check fails.
private abbrev badLabels : VertexRow := (0, [(1, 0), (2, 1)], [(3, 1)])

example : labelsOk edges [(0, 1)] badLabels = false ∧ touchesOk edges [(0, 1)] badLabels = true ∧
    cliquesOk edges [(0, 1)] badLabels = true := by
  decide +kernel

example : verifier (bitEncode (cycle 1),
    bitEncode ((edges, [(0, 1)], badLabels :: goodRows.tail) : Witness)) = false := by
  decide +kernel

-- A row of `2` that omits the label touched by its neighbor `3` is rejected: only the touch
-- check fails.
private abbrev badTouches : VertexRow := (2, [(0, 0)], [])

example : labelsOk edges [(0, 1)] badTouches = true ∧
    touchesOk edges [(0, 1)] badTouches = false ∧ cliquesOk edges [(0, 1)] badTouches = true := by
  decide +kernel

example : verifier (bitEncode (cycle 1), bitEncode ((edges, [(0, 1)],
    [goodRows[0], goodRows[1], badTouches, goodRows[3]]) : Witness)) = false := by
  decide +kernel

-- Without a row for `3`, an end of the kept edge `2 – 3`, the certificate is rejected.
example : rowsCover edges [(0, 1)] goodRows.dropLast = false := by
  decide +kernel

example : verifier (bitEncode (cycle 1),
    bitEncode ((edges, [(0, 1)], goodRows.dropLast) : Witness)) = false := by
  decide +kernel

-- An edge list with the edge `0 – 1` in both orientations is rejected, although the rows pass:
-- only the coloring check rejects it.
example : verifier (bitEncode ((2, [(0, 1), (1, 0)], 0) : ChordalEdgeDeletionInstance),
    bitEncode (([(0, 1), (1, 0)], [], [(0, [], []), (1, [], [])]) : Witness)) = false := by
  decide +kernel

example : rowsCover [(0, 1), (1, 0)] [] [(0, [], []), (1, [], [])] = true ∧
    ([(0, [], []), (1, [], [])] : List VertexRow).all (fun r => labelsOk [(0, 1), (1, 0)] [] r &&
      touchesOk [(0, 1), (1, 0)] [] r && cliquesOk [(0, 1), (1, 0)] [] r) = true := by
  decide +kernel

-- A certificate that does not decode is rejected.
example : verifier (bitEncode (cycle 1), [true]) = false := by
  decide +kernel

example : chordalEdgeDeletionDec ∈ Cslib.Complexity.NP :=
  chordalEdgeDeletion_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion
