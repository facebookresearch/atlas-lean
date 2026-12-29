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
/-- For representative 0 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_0 : Extension c16[0]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 1 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_1 : Extension c16[1]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 2 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_2 : Extension c16[2]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps16To20_3 : List Entry :=
  [⟨[2210, 1104, 3], 6, #[3, 8, 2, 19, 12, 14, 15, 16, 6, 5, 13, 11, 17, 18, 9, 10, 0, 4, 7,
     1]⟩,
   ⟨[1105, 2208, 3], 6, #[7, 4, 2, 19, 12, 14, 15, 16, 6, 5, 13, 11, 17, 18, 9, 10, 1, 3, 8,
     0]⟩,
   ⟨[16905, 2208, 5], 7, #[11, 2, 3, 8, 6, 16, 7, 14, 9, 13, 4, 15, 18, 12, 19, 17, 0, 5, 10,
     1]⟩,
   ⟨[2212, 16904, 5], 7, #[5, 2, 10, 8, 6, 16, 7, 14, 9, 13, 4, 15, 18, 12, 19, 17, 1, 3, 11,
     0]⟩,
   ⟨[16906, 1104, 6], 8, #[2, 11, 3, 8, 18, 4, 15, 6, 9, 13, 12, 7, 14, 16, 19, 17, 0, 5, 10,
     1]⟩,
   ⟨[1108, 16904, 6], 8, #[2, 5, 10, 8, 18, 4, 15, 6, 9, 13, 12, 7, 14, 16, 19, 17, 1, 3, 11,
     0]⟩,
   ⟨[33029, 2208, 9], 8, #[11, 2, 8, 3, 4, 18, 6, 15, 13, 9, 7, 12, 16, 14, 17, 19, 0, 5, 10,
     1]⟩,
   ⟨[2216, 33028, 9], 8, #[5, 2, 8, 10, 4, 18, 6, 15, 13, 9, 7, 12, 16, 14, 17, 19, 1, 3, 11,
     0]⟩,
   ⟨[33030, 1104, 10], 7, #[2, 11, 8, 3, 16, 6, 14, 7, 13, 9, 15, 4, 12, 18, 17, 19, 0, 5,
     10, 1]⟩,
   ⟨[1112, 33028, 10], 7, #[2, 5, 8, 10, 16, 6, 14, 7, 13, 9, 15, 4, 12, 18, 17, 19, 1, 3,
     11, 0]⟩,
   ⟨[8195, 2208, 81], 8, #[14, 9, 1, 0, 12, 13, 16, 17, 3, 5, 8, 15, 18, 19, 10, 11, 6, 7, 4,
     2]⟩,
   ⟨[16904, 8198, 84], 5, #[0, 10, 12, 11, 16, 3, 13, 2, 9, 15, 8, 7, 14, 18, 19, 17, 6, 4,
     5, 1]⟩,
   ⟨[33028, 8202, 88], 3, #[0, 9, 10, 14, 16, 5, 12, 1, 13, 7, 8, 2, 11, 18, 15, 17, 6, 4, 3,
     19]⟩,
   ⟨[4099, 1104, 162], 8, #[9, 14, 0, 1, 13, 12, 17, 16, 5, 3, 15, 8, 19, 18, 11, 10, 6, 7,
     4, 2]⟩,
   ⟨[16904, 4101, 164], 3, #[8, 19, 11, 7, 6, 15, 4, 13, 10, 12, 3, 9, 18, 14, 17, 16, 5, 1,
     2, 0]⟩,
   ⟨[33028, 4105, 168], 5, #[10, 0, 11, 12, 3, 16, 2, 13, 15, 9, 7, 8, 18, 14, 17, 19, 6, 4,
     5, 1]⟩,
   ⟨[2208, 521, 261], 4, #[12, 1, 8, 9, 4, 18, 7, 15, 11, 10, 5, 14, 19, 13, 17, 16, 3, 2, 6,
     0]⟩,
   ⟨[1104, 522, 262], 4, #[1, 12, 9, 8, 18, 4, 15, 7, 10, 11, 14, 5, 13, 19, 16, 17, 2, 3, 6,
     0]⟩,
   ⟨[32774, 16394, 1104], 5, #[1, 14, 9, 8, 17, 4, 15, 6, 10, 11, 13, 5, 12, 16, 18, 19, 7,
     2, 3, 0]⟩,
   ⟨[32773, 16393, 2208], 5, #[14, 1, 8, 9, 4, 17, 6, 15, 11, 10, 5, 13, 16, 12, 19, 18, 7,
     3, 2, 0]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 3 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 9. -/
theorem extend16To20_3 : Extension c16[3]! 6 3 9 c20 := by
  refine ⟨maps16To20_3, by decide +kernel, ?_⟩
  refine CoveredRange.join 164 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 16642 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 4 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_4 : Extension c16[4]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 5 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_5 : Extension c16[5]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
