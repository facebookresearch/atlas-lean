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
/-- For representative 24 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_24 : Extension c16[24]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps16To21_25 : List Entry :=
  [⟨[34826, 163, 83, 9220], 2, #[11, 18, 1, 5, 17, 15, 14, 16, 4, 3, 6, 10, 9, 19, 7, 20, 0,
     12, 13, 8, 2]⟩,
   ⟨[9221, 163, 83, 34824], 2, #[18, 11, 5, 1, 16, 14, 15, 17, 3, 4, 10, 6, 7, 20, 9, 19, 0,
     13, 12, 8, 2]⟩,
   ⟨[34828, 165, 85, 16898], 3, #[13, 1, 19, 5, 17, 9, 16, 7, 3, 10, 0, 15, 12, 8, 18, 20, 2,
     14, 11, 6, 4]⟩,
   ⟨[16899, 165, 85, 34824], 3, #[19, 5, 13, 1, 16, 7, 17, 9, 0, 15, 3, 10, 8, 12, 20, 18, 2,
     14, 11, 6, 4]⟩,
   ⟨[9228, 170, 90, 4353], 3, #[1, 13, 5, 19, 7, 16, 9, 17, 10, 3, 15, 0, 18, 20, 12, 8, 2,
     11, 14, 6, 4]⟩,
   ⟨[4355, 170, 90, 9220], 3, #[5, 19, 1, 13, 9, 17, 7, 16, 15, 0, 10, 3, 20, 18, 8, 12, 2,
     11, 14, 6, 4]⟩,
   ⟨[16906, 172, 92, 4353], 2, #[1, 5, 11, 18, 14, 16, 17, 15, 6, 10, 4, 3, 19, 9, 20, 7, 0,
     12, 13, 8, 2]⟩,
   ⟨[4357, 172, 92, 16898], 2, #[5, 1, 18, 11, 15, 17, 16, 14, 10, 6, 3, 4, 20, 7, 19, 9, 0,
     13, 12, 8, 2]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 25 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 15. -/
theorem extend16To21_25 : Extension c16[25]! 6 4 15 c21 := by
  refine ⟨maps16To21_25, by decide +kernel, ?_⟩
  refine CoveredRange.join 4353 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 32780 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 26 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_26 : Extension c16[26]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 27 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_27 : Extension c16[27]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 28 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_28 : Extension c16[28]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 29 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c21` with root degree 4, row sizes in `[3, 6)` and total
row size at most 14. -/
theorem extend16To21_29 : Extension c16[29]! 6 4 14 c21 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
