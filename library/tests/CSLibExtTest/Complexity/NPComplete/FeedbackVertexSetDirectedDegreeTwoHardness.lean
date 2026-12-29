/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct

/-!
# SAT reduces to FEEDBACK VERTEX SET on digraphs with in- and out-degree at most 2: tests
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoHardness

open MetaMathlibExt.Complexity.NPComplete FeedbackVertexSetDirectedDegreeTwo
open MetaMathlibExt.BitstringEncoding (bitEncode)
open Cslib.Complexity
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest)

-- The ends of the edges of the path `0 - 1 - 2`, each listed once.
example : ends [(0, 1), (1, 2)] = [0, 1, 2] := by decide +kernel

-- The map starts from VERTEX COVER. Each vertex that ends an edge gets a gadget: a chain of entry
-- nodes, one for each edge position, leads to the vertex, and the vertex leads to a chain of exit
-- nodes. For the edge at position `j`, exit node `j` of each end has an arc to entry node `j` of the
-- other end. The bound is the bound of the cover.
-- One edge on two vertices: entry nodes `2` and `4`, exit nodes `3` and `5`, and the single
-- directed cycle `2 → 0 → 3 → 4 → 1 → 5 → 2`, met by one vertex.
example : toFVS (2, [(0, 1)], 1, 0) =
    (6, [(0, 3), (2, 0), (1, 5), (4, 1), (3, 4), (5, 2)], 1) := by
  decide +kernel

-- A bound of `0` with no edge gives a fixed yes-instance, and a bound above the vertex count a
-- fixed no-instance.
example : toFVS (3, [], 0, 0) = (1, [], 1) := by decide +kernel
example : toFVS (1, [], 2, 1) = (0, [], 0) := by decide +kernel

-- A bit string that does not decode as a VERTEX COVER instance maps to the fixed no-instance.
example : toBits (cliqueToDensest [true]) =
    bitEncode ((0, [], 0) : FeedbackVertexSetDirectedInstance) := by
  decide +kernel

-- SAT reduces to the problem, so it is NP-hard.
example : NPHard feedbackVertexSetDirectedDegreeTwoDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_feedbackVertexSetDirectedDegreeTwo

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoHardness
