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

private def maps15To20_3 : List Entry :=
  [⟨[8345, 16402, 4164, 49], 10, #[1, 19, 6, 5, 18, 9, 14, 13, 8, 7, 12, 11, 16, 15, 0, 3,
     10, 2, 17, 4]⟩,
   ⟨[8344, 4165, 16418, 49], 9, #[0, 1, 8, 10, 15, 14, 12, 13, 5, 4, 9, 7, 16, 17, 2, 3, 19,
     11, 18, 6]⟩,
   ⟨[8329, 4196, 16402, 49], 9, #[0, 2, 10, 8, 14, 15, 13, 12, 4, 5, 7, 9, 17, 16, 1, 3, 19,
     18, 11, 6]⟩,
   ⟨[4197, 16418, 8328, 49], 10, #[1, 0, 5, 6, 9, 18, 13, 14, 7, 8, 11, 12, 15, 16, 19, 3,
     10, 2, 17, 4]⟩,
   ⟨[17446, 16394, 4161, 1041], 10, #[11, 15, 4, 3, 10, 1, 16, 0, 7, 8, 18, 2, 14, 19, 13, 6,
     12, 9, 17, 5]⟩,
   ⟨[16422, 16410, 4161, 1041], 9, #[7, 17, 3, 6, 15, 19, 16, 2, 4, 5, 11, 0, 12, 1, 13, 8,
     9, 18, 14, 10]⟩,
   ⟨[18458, 16390, 8321, 2081], 10, #[11, 13, 3, 4, 1, 10, 0, 16, 8, 7, 2, 18, 19, 14, 15, 6,
     12, 9, 17, 5]⟩,
   ⟨[16422, 16410, 8321, 2081], 9, #[7, 13, 6, 3, 19, 15, 2, 16, 5, 4, 0, 11, 1, 12, 17, 8,
     9, 14, 18, 10]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 3 on 15 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend15To20_3 : Extension c15[3]! 6 4 14 c20 := by
  refine ⟨maps15To20_3, by decide +kernel, ?_⟩
  refine CoveredRange.join 1041 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 8197 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

private def maps15To20_4 : List Entry :=
  [⟨[8345, 16402, 4164, 49], 14, #[2, 11, 7, 3, 16, 19, 9, 4, 10, 13, 14, 8, 18, 17, 6, 0,
     12, 5, 15, 1]⟩,
   ⟨[8344, 4165, 16418, 49], 10, #[0, 1, 11, 12, 15, 14, 9, 10, 3, 4, 5, 6, 17, 18, 2, 7, 19,
     13, 16, 8]⟩,
   ⟨[8329, 4196, 16402, 49], 10, #[0, 2, 12, 11, 14, 15, 10, 9, 4, 3, 6, 5, 18, 17, 1, 7, 19,
     16, 13, 8]⟩,
   ⟨[4197, 16418, 8328, 49], 14, #[2, 6, 3, 7, 19, 16, 4, 9, 13, 10, 8, 14, 17, 18, 11, 0,
     12, 5, 15, 1]⟩,
   ⟨[305, 101, 16418, 8328], 10, #[11, 12, 0, 1, 7, 17, 8, 4, 16, 10, 19, 2, 14, 18, 6, 3, 5,
     13, 15, 9]⟩,
   ⟨[561, 153, 16402, 4164], 10, #[11, 6, 1, 0, 17, 7, 4, 8, 10, 16, 2, 19, 18, 14, 12, 3, 5,
     13, 15, 9]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 4 on 15 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend15To20_4 : Extension c15[4]! 6 4 14 c20 := by
  refine ⟨maps15To20_4, by decide +kernel, ?_⟩
  refine CoveredRange.join 137 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 521 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 2312 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

private def maps15To20_5 : List Entry :=
  [⟨[16722, 16452, 2057, 35], 10, #[1, 14, 10, 7, 6, 8, 17, 9, 16, 12, 5, 13, 11, 15, 3, 19,
     0, 4, 18, 2]⟩,
   ⟨[403, 18440, 16418, 133], 10, #[3, 14, 10, 7, 6, 8, 9, 17, 16, 12, 5, 13, 11, 15, 1, 4,
     19, 0, 18, 2]⟩,
   ⟨[403, 24608, 16648, 133], 14, #[0, 9, 12, 10, 7, 13, 19, 15, 18, 14, 3, 4, 8, 17, 2, 1,
     11, 6, 16, 5]⟩,
   ⟨[147, 141, 24608, 16648], 10, #[9, 8, 7, 16, 0, 10, 3, 17, 14, 19, 1, 4, 2, 18, 5, 12, 6,
     15, 13, 11]⟩,
   ⟨[16722, 16452, 8225, 265], 14, #[2, 9, 12, 10, 7, 13, 15, 19, 18, 14, 3, 4, 8, 17, 0, 11,
     6, 1, 16, 5]⟩,
   ⟨[16466, 16460, 8225, 265], 10, #[5, 8, 7, 16, 0, 10, 17, 3, 14, 19, 1, 4, 2, 18, 9, 12,
     6, 15, 13, 11]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 5 on 15 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend15To20_5 : Extension c15[5]! 6 4 14 c20 := by
  refine ⟨maps15To20_5, by decide +kernel, ?_⟩
  refine CoveredRange.join 131 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 145 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 322 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 4416 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
