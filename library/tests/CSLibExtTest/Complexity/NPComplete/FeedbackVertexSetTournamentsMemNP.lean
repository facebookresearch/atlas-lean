/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsMemNP
meta import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsMemNP

/-!
# Tests for FEEDBACK VERTEX SET in tournaments

The tests cover partitions, triangles, budget bounds, malformed inputs and noncanonical codes.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTournamentsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
  (FeedbackVertexSetDirectedInstance)

example : feedbackVertexSetTournamentsDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetTournaments_mem_NP

private meta def triangle : FeedbackVertexSetDirectedInstance := (3, [(0, 1), (1, 2), (2, 0)], 1)

-- The directed triangle needs a deletion, and any one vertex suffices.
#guard check triangle ([], [0, 1, 2]) == false
#guard check triangle ([0], [2, 1]) == true
#guard check triangle ([0, 1], [2]) == false
#guard check triangle ([0], [0, 1]) == false
#guard check triangle ([0], [1]) == false

-- A singleton allows deleting all or none, but still requires a positive bound.
#guard check (1, [], 1) ([0], []) == true
#guard check (1, [], 1) ([], [0]) == true
#guard check (1, [], 0) ([], [0]) == false
#guard check (1, [], 2) ([0], []) == false

-- Missing pairs and pairs with both orientations are not tournaments.
#guard check (2, [], 1) ([0], [1]) == false
#guard check (2, [(0, 1), (1, 0)], 1) ([0], [1]) == false

private meta def witness : List ℕ × List ℕ := ([0], [1, 2])

#guard verify (bitEncode triangle, bitEncode witness) == true
#guard verify ([], bitEncode witness) == false
#guard verify (bitEncode triangle, []) == false

-- `[false]` also decodes as 2. The extra arc repeats `(1, 2)` despite its different bits.
private meta def raw (arcs : List (ℕ × ℕ)) : List Bool :=
  delimit (bitEncode 3) ++ delimit (bitEncode arcs ++ delimit (delimit [true] ++ [false])) ++
    bitEncode 1

#guard verify (raw [(0, 1), (2, 0)], bitEncode witness) == true
#guard verify (raw triangle.2.1, bitEncode witness) == false

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTournamentsMemNP
