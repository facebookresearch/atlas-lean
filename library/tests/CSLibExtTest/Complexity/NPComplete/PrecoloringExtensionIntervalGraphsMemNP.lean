/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsMemNP
meta import CSLibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the interval certificate in precoloring extension
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension (PrecoloringExtensionInstance)
open MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs

example : precoloringExtensionIntervalGraphsDec ∈ Cslib.Complexity.NP :=
  precoloringExtensionIntervalGraphs_mem_NP

private def input (i : PrecoloringExtensionInstance) := bitEncode i
private def table (t : List (ℕ × ℕ)) := bitEncode t
private def path := input (3, [(1, 0), (1, 2)], [1, 0, 1], 2)
private def touching := table [(0, 1), (1, 2), (2, 2)]

-- A reversed edge, intersections at single endpoints, and a singleton interval.
#guard check path touching
-- Missing adjacency, spurious adjacency, reversed interval, missing vertex and malformed table.
#guard !check path (table [(0, 0), (1, 2), (2, 2)])
#guard !check path (table [(0, 2), (1, 2), (2, 2)])
#guard !check (input (1, [], [0], 1)) (table [(1, 0)])
#guard !check path (table [(0, 1), (1, 2)])
#guard !check path [true]
#guard !check [] []
#guard check (input (0, [], [], 1)) []
#guard !check (input (0, [], [], 0)) []

-- Even an always-accepting first verifier must respect its own length bound.
#guard verify (fun _ => 1) (fun _ => true) (path, delimit [true] ++ touching)
#guard !verify (fun _ => 1) (fun _ => true) (path, delimit [true, false] ++ touching)
#guard !verify (fun _ => 1) (fun _ => false) (path, delimit [true] ++ touching)

end CSLibExtTest.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsMemNP
