/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Cores

/-!
# Extensions to 20 vertices

For each source representative treated here, the candidates pass the order check and a single
list of relabeling entries suffices for the search over all first masks. At each surviving leaf
the list supplies a relabeling into the target catalogue or some vertex has degree below the
root degree. The checks run sequentially to limit memory use.
-/

set_option Elab.async false

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 0 on 15 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend15To20_0 : Extension c15[0]! 6 4 14 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  refine CoveredRange.join 8576 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 1 on 15 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend15To20_1 : Extension c15[1]! 6 4 14 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  refine CoveredRange.join 8384 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 2 on 15 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend15To20_2 : Extension c15[2]! 6 4 14 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  refine CoveredRange.join 10242 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
