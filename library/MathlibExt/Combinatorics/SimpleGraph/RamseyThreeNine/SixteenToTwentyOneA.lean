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
/-- For representative 0 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_0 : Extension c16[0]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 1 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_1 : Extension c16[1]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  refine CoveredRange.join 10256 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 2 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_2 : Extension c16[2]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps16To21_3 : List Entry :=
  [⟨[16907, 2210, 1104, 7], 3, #[8, 19, 0, 3, 11, 12, 14, 15, 5, 7, 6, 16, 17, 13, 20, 9, 1,
     4, 10, 18, 2]⟩,
   ⟨[2214, 16906, 1104, 7], 2, #[3, 18, 7, 4, 13, 9, 12, 10, 5, 16, 8, 14, 17, 11, 20, 15, 1,
     2, 6, 19, 0]⟩,
   ⟨[16907, 1105, 2208, 7], 3, #[20, 7, 1, 2, 16, 6, 17, 13, 4, 8, 11, 12, 15, 14, 19, 10, 0,
     5, 9, 18, 3]⟩,
   ⟨[16906, 2212, 1105, 7], 0, #[9, 6, 5, 0, 16, 11, 18, 15, 3, 14, 10, 17, 19, 13, 20, 12,
     1, 8, 7, 4, 2]⟩,
   ⟨[16905, 2210, 1108, 7], 0, #[7, 8, 4, 0, 16, 11, 18, 15, 3, 14, 10, 17, 19, 13, 20, 12,
     2, 6, 9, 5, 1]⟩,
   ⟨[2214, 1108, 16904, 7], 3, #[5, 9, 18, 2, 16, 6, 17, 13, 4, 8, 11, 12, 15, 14, 19, 10, 3,
     1, 7, 20, 0]⟩,
   ⟨[1109, 16905, 2208, 7], 2, #[19, 2, 6, 4, 13, 9, 12, 10, 5, 16, 8, 14, 17, 11, 20, 15, 0,
     3, 7, 18, 1]⟩,
   ⟨[1109, 2212, 16904, 7], 3, #[10, 4, 18, 3, 11, 12, 14, 15, 5, 7, 6, 16, 17, 13, 20, 9, 2,
     0, 8, 19, 1]⟩,
   ⟨[33031, 2210, 1104, 11], 3, #[7, 20, 2, 1, 6, 16, 13, 17, 8, 4, 12, 11, 14, 15, 10, 19,
     0, 5, 9, 18, 3]⟩,
   ⟨[2218, 33030, 1104, 11], 2, #[2, 19, 4, 6, 9, 13, 10, 12, 16, 5, 14, 8, 11, 17, 15, 20,
     0, 3, 7, 18, 1]⟩,
   ⟨[33031, 1105, 2208, 11], 3, #[19, 8, 3, 0, 12, 11, 15, 14, 7, 5, 16, 6, 13, 17, 9, 20, 1,
     4, 10, 18, 2]⟩,
   ⟨[33030, 2216, 1105, 11], 0, #[8, 7, 0, 4, 11, 16, 15, 18, 14, 3, 17, 10, 13, 19, 12, 20,
     2, 9, 6, 5, 1]⟩,
   ⟨[33029, 2210, 1112, 11], 0, #[6, 9, 0, 5, 11, 16, 15, 18, 14, 3, 17, 10, 13, 19, 12, 20,
     1, 7, 8, 4, 2]⟩,
   ⟨[2218, 1112, 33028, 11], 3, #[4, 10, 3, 18, 12, 11, 15, 14, 7, 5, 16, 6, 13, 17, 9, 20,
     2, 0, 8, 19, 1]⟩,
   ⟨[1113, 33029, 2208, 11], 2, #[18, 3, 4, 7, 9, 13, 10, 12, 16, 5, 14, 8, 11, 17, 15, 20,
     1, 2, 6, 19, 0]⟩,
   ⟨[1113, 2216, 33028, 11], 3, #[9, 5, 2, 18, 6, 16, 13, 17, 8, 4, 12, 11, 14, 15, 10, 19,
     3, 1, 7, 20, 0]⟩,
   ⟨[16905, 8199, 85, 2208], 2, #[20, 2, 10, 3, 12, 7, 13, 6, 1, 17, 0, 15, 16, 18, 19, 14,
     4, 11, 8, 9, 5]⟩,
   ⟨[8199, 2212, 85, 16904], 3, #[15, 4, 20, 0, 11, 8, 14, 10, 1, 9, 2, 17, 16, 19, 18, 7, 3,
     13, 12, 6, 5]⟩,
   ⟨[33029, 8203, 89, 2208], 1, #[17, 4, 3, 12, 7, 14, 15, 9, 16, 0, 20, 5, 13, 19, 10, 18,
     2, 11, 8, 6, 1]⟩,
   ⟨[8203, 2216, 89, 33028], 2, #[17, 5, 0, 19, 8, 16, 11, 15, 7, 2, 4, 12, 13, 20, 6, 18, 1,
     10, 14, 9, 3]⟩,
   ⟨[16906, 4103, 166, 1104], 1, #[0, 19, 11, 1, 16, 5, 10, 13, 2, 12, 9, 3, 18, 14, 17, 6,
     20, 15, 7, 8, 4]⟩,
   ⟨[4103, 1108, 166, 16904], 2, #[5, 17, 19, 0, 16, 8, 15, 11, 2, 7, 12, 4, 20, 13, 18, 6,
     1, 10, 14, 9, 3]⟩,
   ⟨[33030, 4107, 170, 1104], 2, #[2, 20, 3, 10, 7, 12, 6, 13, 17, 1, 15, 0, 18, 16, 14, 19,
     4, 11, 8, 9, 5]⟩,
   ⟨[4107, 1112, 170, 33028], 3, #[4, 15, 0, 20, 8, 11, 10, 14, 9, 1, 17, 2, 19, 16, 7, 18,
     3, 13, 12, 6, 5]⟩,
   ⟨[2210, 523, 263, 1104], 0, #[14, 20, 1, 2, 10, 17, 13, 19, 7, 6, 11, 16, 18, 15, 9, 8, 3,
     5, 4, 12, 0]⟩,
   ⟨[1105, 523, 263, 2208], 0, #[20, 14, 2, 1, 17, 10, 19, 13, 6, 7, 16, 11, 15, 18, 8, 9, 3,
     4, 5, 12, 0]⟩,
   ⟨[32775, 16395, 2210, 1104], 2, #[16, 20, 0, 1, 8, 14, 11, 17, 3, 2, 9, 13, 12, 10, 19,
     18, 5, 15, 7, 6, 4]⟩,
   ⟨[32775, 16395, 1105, 2208], 2, #[20, 16, 1, 0, 14, 8, 17, 11, 2, 3, 13, 9, 10, 12, 18,
     19, 5, 15, 6, 7, 4]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 3 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 15. -/
theorem extend16To21_3 : Extension c16[3]! 6 4 15 c21 := by
  refine ⟨maps16To21_3, by decide +kernel, ?_⟩
  refine CoveredRange.join 84 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 2178 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 16904 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 4 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_4 : Extension c16[4]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 5 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_5 : Extension c16[5]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
