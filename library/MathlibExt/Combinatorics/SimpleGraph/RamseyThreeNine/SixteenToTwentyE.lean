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
/-- For representative 24 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_24 : Extension c16[24]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps16To20_25 : List Entry :=
  [⟨[34826, 9220, 3], 12, #[1, 11, 6, 5, 9, 3, 4, 10, 7, 8, 14, 13, 15, 18, 16, 17, 0, 2, 12,
     19]⟩,
   ⟨[9221, 34824, 3], 12, #[11, 1, 5, 6, 10, 4, 3, 9, 8, 7, 13, 14, 16, 17, 15, 18, 0, 2, 12,
     19]⟩,
   ⟨[34828, 16898, 5], 13, #[1, 8, 11, 7, 9, 5, 10, 6, 3, 14, 4, 13, 15, 16, 18, 17, 0, 2,
     12, 19]⟩,
   ⟨[16899, 34824, 5], 13, #[11, 7, 1, 8, 10, 6, 9, 5, 4, 13, 3, 14, 16, 15, 17, 18, 0, 2,
     12, 19]⟩,
   ⟨[9228, 4353, 10], 13, #[7, 2, 8, 12, 5, 9, 6, 10, 13, 4, 14, 3, 17, 18, 16, 15, 19, 1,
     11, 0]⟩,
   ⟨[4355, 9220, 10], 13, #[7, 11, 8, 1, 5, 9, 6, 10, 13, 4, 14, 3, 17, 18, 16, 15, 0, 2, 12,
     19]⟩,
   ⟨[16906, 4353, 12], 12, #[5, 6, 2, 12, 3, 9, 10, 4, 13, 14, 8, 7, 17, 16, 18, 15, 19, 1,
     11, 0]⟩,
   ⟨[4357, 16898, 12], 12, #[5, 6, 11, 1, 3, 9, 10, 4, 13, 14, 8, 7, 17, 16, 18, 15, 0, 2,
     12, 19]⟩,
   ⟨[34824, 161, 81], 7, #[12, 0, 1, 9, 18, 17, 15, 13, 8, 5, 3, 14, 16, 11, 10, 19, 7, 6, 4,
     2]⟩,
   ⟨[9220, 162, 82], 7, #[0, 12, 9, 1, 13, 15, 17, 18, 5, 8, 14, 3, 10, 19, 16, 11, 6, 7, 4,
     2]⟩,
   ⟨[16898, 164, 84], 7, #[1, 9, 12, 0, 15, 13, 18, 17, 3, 14, 8, 5, 11, 16, 19, 10, 7, 6, 4,
     2]⟩,
   ⟨[4353, 168, 88], 7, #[9, 1, 0, 12, 17, 18, 13, 15, 14, 3, 5, 8, 19, 10, 11, 16, 6, 7, 4,
     2]⟩,
   ⟨[9220, 2058, 259], 0, #[5, 14, 7, 6, 11, 9, 4, 10, 13, 8, 16, 12, 15, 19, 18, 17, 2, 1,
     3, 0]⟩,
   ⟨[16898, 2060, 261], 0, #[6, 7, 14, 5, 9, 11, 10, 4, 12, 16, 8, 13, 17, 18, 19, 15, 1, 2,
     3, 0]⟩,
   ⟨[34824, 1029, 515], 0, #[14, 5, 6, 7, 10, 4, 9, 11, 8, 13, 12, 16, 18, 17, 15, 19, 2, 1,
     3, 0]⟩,
   ⟨[4353, 1036, 522], 0, #[7, 6, 5, 14, 4, 10, 11, 9, 16, 12, 13, 8, 19, 15, 17, 18, 1, 2,
     3, 0]⟩,
   ⟨[32778, 9220, 4099], 1, #[4, 14, 11, 5, 8, 10, 9, 13, 12, 7, 15, 6, 17, 19, 16, 18, 1, 3,
     2, 0]⟩,
   ⟨[32780, 16898, 4101], 1, #[5, 11, 14, 4, 10, 8, 13, 9, 6, 15, 7, 12, 18, 16, 19, 17, 2,
     3, 1, 0]⟩,
   ⟨[16394, 8204, 4353], 1, #[11, 5, 4, 14, 9, 13, 8, 10, 15, 6, 12, 7, 19, 17, 18, 16, 3, 1,
     2, 0]⟩,
   ⟨[34824, 16387, 8197], 1, #[14, 4, 5, 11, 13, 9, 10, 8, 7, 12, 6, 15, 16, 18, 17, 19, 2,
     1, 3, 0]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 25 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 9. -/
theorem extend16To20_25 : Extension c16[25]! 6 3 9 c20 := by
  refine ⟨maps16To20_25, by decide +kernel, ?_⟩
  refine CoveredRange.join 261 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 16418 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 26 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_26 : Extension c16[26]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 27 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_27 : Extension c16[27]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 28 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_28 : Extension c16[28]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 29 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_29 : Extension c16[29]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
