/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Cores

/-!
# Extensions to 13 vertices

For each source representative treated here, the candidates pass the order check and a single
list of relabeling entries suffices for the search over all first masks. At each surviving leaf
the list supplies a relabeling into the target catalogue or some vertex has degree below the
root degree. The checks run sequentially to limit memory use.
-/

set_option Elab.async false

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

private def maps8To13_0 : List Entry :=
  [⟨[140, 69, 42, 19], 0, #[0, 5, 9, 3, 8, 11, 4, 7, 2, 10, 1, 6, 12]⟩,
   ⟨[138, 76, 35, 21], 0, #[0, 5, 10, 7, 6, 12, 9, 1, 3, 2, 11, 4, 8]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 0 on 8 vertices there exists a list of relabeling entries certifying the
complete extension search into `c13` with root degree 4, row sizes in `[3, 4)` and total row
size at most 12. -/
theorem extend8To13_0 : Extension c8[0]! 4 4 12 c13 := by
  refine ⟨maps8To13_0, by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
