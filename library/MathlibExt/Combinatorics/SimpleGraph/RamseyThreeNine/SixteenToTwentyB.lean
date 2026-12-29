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
/-- For representative 6 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_6 : Extension c16[6]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 7 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_7 : Extension c16[7]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 8 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_8 : Extension c16[8]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 9 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_9 : Extension c16[9]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps16To20_10 : List Entry :=
  [⟨[10754, 5376, 3], 11, #[1, 9, 5, 6, 8, 7, 3, 4, 16, 15, 12, 11, 14, 13, 17, 18, 0, 2, 10,
     19]⟩,
   ⟨[5377, 10752, 3], 11, #[9, 1, 6, 5, 7, 8, 4, 3, 15, 16, 11, 12, 13, 14, 18, 17, 0, 2, 10,
     19]⟩,
   ⟨[10752, 193, 13], 4, #[13, 0, 19, 14, 9, 8, 16, 10, 3, 11, 2, 17, 6, 15, 18, 12, 7, 4, 5,
     1]⟩,
   ⟨[5376, 194, 14], 4, #[0, 13, 14, 19, 8, 9, 10, 16, 11, 3, 17, 2, 15, 6, 12, 18, 7, 4, 5,
     1]⟩,
   ⟨[32771, 10752, 1281], 2, #[16, 7, 8, 6, 9, 10, 5, 4, 14, 17, 12, 13, 11, 15, 18, 19, 2,
     3, 1, 0]⟩,
   ⟨[16387, 5376, 2562], 2, #[7, 16, 6, 8, 10, 9, 4, 5, 17, 14, 13, 12, 15, 11, 19, 18, 2, 3,
     1, 0]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 10 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 9. -/
theorem extend16To20_10 : Extension c16[10]! 6 3 9 c20 := by
  refine ⟨maps16To20_10, by decide +kernel, ?_⟩
  refine CoveredRange.join 8232 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 11 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_11 : Extension c16[11]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
