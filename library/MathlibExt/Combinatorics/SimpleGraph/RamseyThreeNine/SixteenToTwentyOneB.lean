/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Cores

/-!
# Extensions to 21 vertices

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
/-- For representative 6 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_6 : Extension c16[6]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 7 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_7 : Extension c16[7]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 8 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_8 : Extension c16[8]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 9 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_9 : Extension c16[9]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps16To21_10 : List Entry :=
  [⟨[10754, 195, 15, 5376], 0, #[15, 20, 18, 16, 2, 1, 8, 6, 5, 7, 4, 9, 12, 19, 17, 14, 0,
     13, 10, 11, 3]⟩,
   ⟨[5377, 195, 15, 10752], 0, #[20, 15, 16, 18, 1, 2, 6, 8, 7, 5, 9, 4, 19, 12, 14, 17, 0,
     13, 10, 11, 3]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 10 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 15. -/
theorem extend16To21_10 : Extension c16[10]! 6 4 15 c21 := by
  refine ⟨maps16To21_10, by decide +kernel, ?_⟩
  refine CoveredRange.join 6656 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 11 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_11 : Extension c16[11]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
