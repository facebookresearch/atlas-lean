/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Cores

/-!
# Extensions to 15 vertices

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
/-- For representative 0 on 11 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 3, row sizes in `[2, 5)` and total
row size at most 7. -/
theorem extend11To15_0 : Extension c11[0]! 5 3 7 c15 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 1 on 11 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 3, row sizes in `[2, 5)` and total
row size at most 7. -/
theorem extend11To15_1 : Extension c11[1]! 5 3 7 c15 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps11To15_2 : List Entry :=
  [⟨[386, 68, 3], 2, #[3, 6, 2, 5, 14, 4, 12, 8, 7, 10, 9, 1, 13, 11, 0]⟩,
   ⟨[69, 384, 3], 2, #[11, 13, 2, 5, 14, 4, 12, 8, 7, 10, 9, 0, 3, 6, 1]⟩,
   ⟨[388, 34, 5], 2, #[3, 2, 6, 5, 14, 12, 4, 8, 7, 10, 9, 1, 13, 11, 0]⟩,
   ⟨[35, 384, 5], 2, #[11, 2, 13, 5, 14, 12, 4, 8, 7, 10, 9, 0, 3, 6, 1]⟩,
   ⟨[324, 258, 9], 0, #[6, 2, 3, 11, 8, 7, 13, 4, 14, 12, 9, 1, 5, 10, 0]⟩,
   ⟨[290, 260, 9], 0, #[6, 3, 2, 11, 8, 13, 7, 4, 14, 12, 9, 1, 5, 10, 0]⟩,
   ⟨[11, 258, 68], 1, #[6, 8, 2, 14, 7, 5, 13, 3, 11, 12, 10, 0, 4, 9, 1]⟩,
   ⟨[13, 260, 34], 1, #[6, 2, 8, 14, 7, 13, 5, 3, 11, 12, 10, 0, 4, 9, 1]⟩,
   ⟨[196, 130, 17], 0, #[6, 2, 3, 8, 11, 7, 13, 14, 4, 9, 12, 1, 5, 10, 0]⟩,
   ⟨[162, 132, 17], 0, #[6, 3, 2, 8, 11, 13, 7, 14, 4, 9, 12, 1, 5, 10, 0]⟩,
   ⟨[19, 130, 68], 1, #[6, 8, 2, 7, 14, 5, 13, 11, 3, 10, 12, 0, 4, 9, 1]⟩,
   ⟨[21, 132, 34], 1, #[6, 2, 8, 7, 14, 13, 5, 11, 3, 10, 12, 0, 4, 9, 1]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 2 on 11 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 3, row sizes in `[2, 5)` and total
row size at most 7. -/
theorem extend11To15_2 : Extension c11[2]! 5 3 7 c15 := by
  refine ⟨maps11To15_2, by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps11To15_3 : List Entry :=
  [⟨[1029, 384, 3], 0, #[13, 5, 0, 6, 8, 4, 1, 9, 12, 11, 14, 2, 7, 10, 3]⟩,
   ⟨[386, 1028, 3], 0, #[7, 10, 0, 6, 8, 4, 1, 9, 12, 11, 14, 3, 5, 13, 2]⟩,
   ⟨[388, 66, 5], 1, #[5, 4, 8, 6, 7, 3, 9, 10, 12, 14, 11, 2, 1, 13, 0]⟩,
   ⟨[67, 384, 5], 1, #[13, 4, 1, 6, 7, 3, 9, 10, 12, 14, 11, 0, 5, 8, 2]⟩,
   ⟨[322, 260, 17], 0, #[5, 8, 4, 7, 10, 3, 9, 2, 14, 13, 12, 0, 6, 11, 1]⟩,
   ⟨[19, 1028, 258], 0, #[7, 11, 1, 5, 13, 2, 0, 3, 12, 10, 14, 8, 6, 9, 4]⟩,
   ⟨[21, 260, 66], 6, #[5, 4, 9, 6, 12, 2, 8, 1, 10, 13, 11, 14, 3, 7, 0]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 3 on 11 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 3, row sizes in `[2, 5)` and total
row size at most 7. -/
theorem extend11To15_3 : Extension c11[3]! 5 3 7 c15 := by
  refine ⟨maps11To15_3, by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps11To15_4 : List Entry :=
  [⟨[518, 136, 5], 7, #[0, 14, 11, 5, 4, 8, 6, 13, 2, 9, 12, 1, 7, 10, 3]⟩,
   ⟨[550, 136, 5], 0, #[1, 6, 10, 3, 8, 12, 7, 13, 4, 11, 9, 0, 2, 14, 5]⟩,
   ⟨[582, 136, 5], 0, #[0, 5, 11, 8, 3, 7, 12, 9, 2, 10, 13, 1, 4, 14, 6]⟩,
   ⟨[137, 514, 5], 7, #[9, 0, 8, 6, 3, 7, 5, 13, 1, 10, 11, 4, 14, 12, 2]⟩,
   ⟨[518, 137, 5], 2, #[7, 3, 9, 4, 0, 13, 2, 12, 1, 11, 6, 5, 10, 8, 14]⟩,
   ⟨[522, 137, 5], 1, #[10, 5, 6, 11, 0, 1, 4, 9, 2, 13, 8, 3, 14, 12, 7]⟩,
   ⟨[546, 137, 5], 1, #[9, 6, 0, 2, 7, 12, 5, 13, 3, 14, 10, 1, 8, 11, 4]⟩,
   ⟨[578, 137, 5], 6, #[7, 5, 14, 4, 2, 6, 11, 8, 1, 12, 13, 0, 9, 10, 3]⟩,
   ⟨[642, 137, 5], 0, #[9, 7, 6, 1, 2, 5, 0, 14, 3, 13, 10, 4, 11, 12, 8]⟩,
   ⟨[518, 138, 5], 1, #[6, 11, 10, 5, 1, 0, 2, 13, 4, 9, 8, 3, 12, 14, 7]⟩,
   ⟨[518, 152, 5], 1, #[0, 2, 9, 6, 12, 7, 3, 14, 5, 13, 10, 1, 11, 8, 4]⟩,
   ⟨[153, 514, 5], 0, #[10, 3, 1, 6, 12, 8, 4, 11, 7, 13, 9, 0, 2, 14, 5]⟩,
   ⟨[518, 392, 5], 6, #[0, 3, 8, 6, 5, 1, 2, 13, 10, 7, 12, 14, 11, 9, 4]⟩,
   ⟨[393, 514, 5], 0, #[11, 8, 0, 5, 7, 3, 2, 10, 12, 9, 13, 1, 4, 14, 6]⟩,
   ⟨[648, 518, 5], 0, #[6, 1, 9, 7, 5, 2, 3, 13, 0, 14, 10, 4, 11, 12, 8]⟩,
   ⟨[261, 136, 6], 7, #[0, 14, 12, 6, 3, 7, 5, 13, 10, 1, 11, 2, 8, 9, 4]⟩,
   ⟨[293, 136, 6], 0, #[6, 1, 10, 3, 8, 12, 7, 13, 11, 4, 9, 0, 2, 14, 5]⟩,
   ⟨[325, 136, 6], 0, #[5, 0, 11, 8, 3, 7, 12, 9, 10, 2, 13, 1, 4, 14, 6]⟩,
   ⟨[261, 137, 6], 1, #[11, 6, 10, 5, 1, 0, 2, 13, 9, 4, 8, 3, 12, 14, 7]⟩,
   ⟨[138, 257, 6], 7, #[0, 9, 8, 6, 3, 7, 5, 13, 10, 1, 11, 4, 14, 12, 2]⟩,
   ⟨[261, 138, 6], 2, #[3, 7, 9, 4, 0, 13, 2, 12, 11, 1, 6, 5, 10, 8, 14]⟩,
   ⟨[265, 138, 6], 1, #[5, 10, 6, 11, 0, 1, 4, 9, 13, 2, 8, 3, 14, 12, 7]⟩,
   ⟨[289, 138, 6], 1, #[6, 9, 0, 2, 7, 12, 5, 13, 14, 3, 10, 1, 8, 11, 4]⟩,
   ⟨[321, 138, 6], 6, #[5, 7, 14, 4, 2, 6, 11, 8, 12, 1, 13, 0, 9, 10, 3]⟩,
   ⟨[385, 138, 6], 0, #[7, 9, 6, 1, 2, 5, 0, 14, 13, 3, 10, 4, 11, 12, 8]⟩,
   ⟨[261, 152, 6], 1, #[2, 0, 9, 6, 12, 7, 3, 14, 13, 5, 10, 1, 11, 8, 4]⟩,
   ⟨[154, 257, 6], 0, #[3, 10, 1, 6, 12, 8, 4, 11, 13, 7, 9, 0, 2, 14, 5]⟩,
   ⟨[650, 257, 6], 0, #[8, 11, 0, 5, 7, 3, 2, 10, 9, 12, 13, 1, 4, 14, 6]⟩,
   ⟨[392, 261, 6], 0, #[1, 6, 9, 7, 5, 2, 3, 13, 14, 0, 10, 4, 11, 12, 8]⟩,
   ⟨[648, 261, 6], 6, #[3, 0, 8, 6, 5, 1, 2, 13, 7, 10, 12, 14, 9, 11, 4]⟩,
   ⟨[522, 68, 9], 7, #[0, 14, 5, 11, 4, 8, 13, 6, 2, 9, 12, 1, 7, 10, 3]⟩,
   ⟨[554, 68, 9], 0, #[1, 6, 3, 10, 8, 12, 13, 7, 4, 11, 9, 0, 2, 14, 5]⟩,
   ⟨[650, 68, 9], 0, #[0, 5, 8, 11, 3, 7, 9, 12, 2, 10, 13, 1, 4, 14, 6]⟩,
   ⟨[69, 514, 9], 7, #[9, 0, 6, 8, 3, 7, 13, 5, 1, 10, 11, 4, 14, 12, 2]⟩,
   ⟨[518, 69, 9], 1, #[10, 5, 11, 6, 0, 1, 9, 4, 2, 13, 8, 3, 14, 12, 7]⟩,
   ⟨[522, 69, 9], 2, #[7, 3, 4, 9, 0, 13, 12, 2, 1, 11, 6, 5, 10, 8, 14]⟩,
   ⟨[546, 69, 9], 1, #[9, 6, 2, 0, 7, 12, 13, 5, 3, 14, 10, 1, 8, 11, 4]⟩,
   ⟨[578, 69, 9], 0, #[9, 7, 1, 6, 2, 5, 14, 0, 3, 13, 10, 4, 11, 12, 8]⟩,
   ⟨[642, 69, 9], 6, #[7, 5, 4, 14, 2, 6, 8, 11, 1, 12, 13, 0, 9, 10, 3]⟩,
   ⟨[522, 70, 9], 1, #[6, 11, 5, 10, 1, 0, 13, 2, 4, 9, 8, 3, 12, 14, 7]⟩,
   ⟨[522, 84, 9], 1, #[0, 2, 6, 9, 12, 7, 14, 3, 5, 13, 10, 1, 11, 8, 4]⟩,
   ⟨[85, 514, 9], 0, #[10, 3, 6, 1, 12, 8, 11, 4, 7, 13, 9, 0, 2, 14, 5]⟩,
   ⟨[522, 324, 9], 6, #[0, 3, 6, 8, 5, 1, 13, 2, 10, 7, 12, 14, 11, 9, 4]⟩,
   ⟨[325, 514, 9], 0, #[11, 8, 5, 0, 7, 3, 10, 2, 12, 9, 13, 1, 4, 14, 6]⟩,
   ⟨[580, 522, 9], 0, #[6, 1, 7, 9, 5, 2, 13, 3, 0, 14, 10, 4, 11, 12, 8]⟩,
   ⟨[265, 68, 10], 7, #[0, 14, 6, 12, 3, 7, 13, 5, 10, 1, 11, 2, 8, 9, 4]⟩,
   ⟨[297, 68, 10], 0, #[6, 1, 3, 10, 8, 12, 13, 7, 11, 4, 9, 0, 2, 14, 5]⟩,
   ⟨[393, 68, 10], 0, #[5, 0, 8, 11, 3, 7, 9, 12, 10, 2, 13, 1, 4, 14, 6]⟩,
   ⟨[265, 69, 10], 1, #[11, 6, 5, 10, 1, 0, 13, 2, 9, 4, 8, 3, 12, 14, 7]⟩,
   ⟨[70, 257, 10], 7, #[0, 9, 6, 8, 3, 7, 13, 5, 10, 1, 11, 4, 14, 12, 2]⟩,
   ⟨[261, 70, 10], 1, #[5, 10, 11, 6, 0, 1, 9, 4, 13, 2, 8, 3, 14, 12, 7]⟩,
   ⟨[265, 70, 10], 2, #[3, 7, 4, 9, 0, 13, 12, 2, 11, 1, 6, 5, 10, 8, 14]⟩,
   ⟨[289, 70, 10], 1, #[6, 9, 2, 0, 7, 12, 13, 5, 14, 3, 10, 1, 8, 11, 4]⟩,
   ⟨[321, 70, 10], 0, #[7, 9, 1, 6, 2, 5, 14, 0, 13, 3, 10, 4, 11, 12, 8]⟩,
   ⟨[385, 70, 10], 6, #[5, 7, 4, 14, 2, 6, 8, 11, 12, 1, 13, 0, 9, 10, 3]⟩,
   ⟨[265, 84, 10], 1, #[2, 0, 6, 9, 12, 7, 14, 3, 13, 5, 10, 1, 11, 8, 4]⟩,
   ⟨[86, 257, 10], 0, #[3, 10, 6, 1, 12, 8, 11, 4, 13, 7, 9, 0, 2, 14, 5]⟩,
   ⟨[582, 257, 10], 0, #[8, 11, 5, 0, 7, 3, 10, 2, 9, 12, 13, 1, 4, 14, 6]⟩,
   ⟨[324, 265, 10], 0, #[1, 6, 7, 9, 5, 2, 13, 3, 14, 0, 10, 4, 11, 12, 8]⟩,
   ⟨[580, 265, 10], 6, #[3, 0, 6, 8, 5, 1, 13, 2, 7, 10, 12, 14, 9, 11, 4]⟩,
   ⟨[518, 21, 136], 1, #[7, 3, 13, 0, 11, 4, 1, 8, 6, 14, 9, 2, 12, 10, 5]⟩,
   ⟨[137, 21, 514], 6, #[12, 2, 3, 0, 11, 4, 14, 9, 6, 13, 8, 1, 10, 7, 5]⟩,
   ⟨[261, 22, 136], 1, #[3, 7, 13, 0, 11, 4, 1, 8, 14, 6, 9, 2, 12, 10, 5]⟩,
   ⟨[138, 22, 257], 6, #[1, 13, 4, 14, 10, 3, 0, 9, 12, 5, 7, 2, 11, 8, 6]⟩,
   ⟨[522, 25, 68], 1, #[7, 3, 0, 13, 11, 4, 8, 1, 6, 14, 9, 2, 12, 10, 5]⟩,
   ⟨[69, 25, 514], 6, #[12, 2, 0, 3, 11, 4, 9, 14, 6, 13, 8, 1, 10, 7, 5]⟩,
   ⟨[265, 26, 68], 1, #[3, 7, 0, 13, 11, 4, 8, 1, 14, 6, 9, 2, 12, 10, 5]⟩,
   ⟨[70, 26, 257], 6, #[1, 13, 14, 4, 10, 3, 9, 0, 12, 5, 7, 2, 11, 8, 6]⟩,
   ⟨[518, 37, 136], 6, #[3, 0, 12, 2, 4, 11, 6, 13, 14, 9, 8, 1, 10, 7, 5]⟩,
   ⟨[137, 37, 514], 1, #[13, 0, 7, 3, 4, 11, 6, 14, 1, 8, 9, 2, 12, 10, 5]⟩,
   ⟨[261, 38, 136], 6, #[0, 3, 12, 2, 4, 11, 6, 13, 9, 14, 8, 1, 10, 7, 5]⟩,
   ⟨[138, 38, 257], 1, #[0, 13, 7, 3, 4, 11, 6, 14, 8, 1, 9, 2, 12, 10, 5]⟩,
   ⟨[522, 41, 68], 6, #[3, 0, 2, 12, 4, 11, 13, 6, 14, 9, 8, 1, 10, 7, 5]⟩,
   ⟨[69, 41, 514], 1, #[13, 0, 3, 7, 4, 11, 14, 6, 1, 8, 9, 2, 12, 10, 5]⟩,
   ⟨[265, 42, 68], 6, #[0, 3, 2, 12, 4, 11, 13, 6, 9, 14, 8, 1, 10, 7, 5]⟩,
   ⟨[70, 42, 257], 1, #[0, 13, 3, 7, 4, 11, 14, 6, 8, 1, 9, 2, 12, 10, 5]⟩,
   ⟨[522, 137, 68], 1, #[4, 1, 7, 14, 2, 5, 10, 12, 0, 8, 13, 3, 11, 9, 6]⟩,
   ⟨[265, 138, 68], 1, #[1, 4, 7, 14, 2, 5, 10, 12, 8, 0, 13, 3, 11, 9, 6]⟩,
   ⟨[522, 265, 68], 2, #[5, 14, 0, 11, 4, 2, 6, 13, 10, 9, 12, 1, 7, 8, 3]⟩,
   ⟨[1034, 265, 68], 0, #[4, 8, 2, 13, 1, 0, 10, 5, 11, 6, 14, 3, 9, 12, 7]⟩,
   ⟨[1033, 522, 68], 0, #[8, 4, 2, 13, 1, 0, 10, 5, 6, 11, 14, 3, 9, 12, 7]⟩,
   ⟨[518, 69, 136], 1, #[4, 1, 14, 7, 2, 5, 12, 10, 0, 8, 13, 3, 11, 9, 6]⟩,
   ⟨[137, 69, 514], 2, #[11, 0, 5, 14, 2, 4, 10, 9, 13, 6, 12, 1, 7, 8, 3]⟩,
   ⟨[265, 69, 514], 1, #[14, 7, 1, 4, 5, 2, 8, 0, 12, 10, 13, 3, 9, 11, 6]⟩,
   ⟨[1033, 69, 514], 0, #[13, 2, 4, 8, 0, 1, 11, 6, 5, 10, 14, 3, 9, 12, 7]⟩,
   ⟨[261, 70, 136], 1, #[1, 4, 14, 7, 2, 5, 12, 10, 8, 0, 13, 3, 11, 9, 6]⟩,
   ⟨[138, 70, 257], 2, #[0, 11, 5, 14, 2, 4, 10, 9, 6, 13, 12, 1, 7, 8, 3]⟩,
   ⟨[522, 70, 257], 1, #[7, 14, 1, 4, 5, 2, 8, 0, 10, 12, 13, 3, 9, 11, 6]⟩,
   ⟨[1034, 70, 257], 0, #[2, 13, 4, 8, 0, 1, 11, 6, 10, 5, 14, 3, 9, 12, 7]⟩,
   ⟨[518, 261, 136], 2, #[5, 14, 11, 0, 4, 2, 13, 6, 10, 9, 12, 1, 7, 8, 3]⟩,
   ⟨[1030, 261, 136], 0, #[4, 8, 13, 2, 1, 0, 5, 10, 11, 6, 14, 3, 9, 12, 7]⟩,
   ⟨[1029, 518, 136], 0, #[8, 4, 13, 2, 1, 0, 5, 10, 6, 11, 14, 3, 9, 12, 7]⟩,
   ⟨[261, 137, 514], 1, #[14, 7, 4, 1, 5, 2, 0, 8, 12, 10, 13, 3, 9, 11, 6]⟩,
   ⟨[1029, 137, 514], 0, #[13, 2, 8, 4, 0, 1, 6, 11, 5, 10, 14, 3, 9, 12, 7]⟩,
   ⟨[518, 138, 257], 1, #[7, 14, 4, 1, 5, 2, 0, 8, 10, 12, 13, 3, 9, 11, 6]⟩,
   ⟨[1030, 138, 257], 0, #[2, 13, 8, 4, 0, 1, 6, 11, 10, 5, 14, 3, 9, 12, 7]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 4 on 11 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 3, row sizes in `[2, 5)` and total
row size at most 8. -/
theorem extend11To15_4 : Extension c11[4]! 5 3 8 c15 := by
  refine ⟨maps11To15_4, by decide +kernel, ?_⟩
  refine CoveredRange.join 6 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 9 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 10 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 24 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 68 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 130 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 257 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  refine CoveredRange.join 514 ?_ ?_
  · apply CoveredRange.single; decide +kernel
  apply CoveredRange.single
  decide +kernel

private def maps11To15_5 : List Entry :=
  [⟨[642, 320, 3], 6, #[5, 13, 3, 4, 0, 14, 8, 7, 11, 10, 9, 1, 6, 12, 2]⟩,
   ⟨[321, 640, 3], 6, #[12, 6, 3, 4, 0, 14, 8, 7, 11, 10, 9, 2, 5, 13, 1]⟩,
   ⟨[7, 514, 320], 1, #[5, 14, 13, 4, 0, 1, 9, 2, 11, 12, 8, 6, 7, 10, 3]⟩,
   ⟨[11, 640, 257], 1, #[14, 5, 4, 13, 1, 0, 2, 9, 12, 11, 8, 7, 6, 10, 3]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 5 on 11 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 3, row sizes in `[2, 5)` and total
row size at most 7. -/
theorem extend11To15_5 : Extension c11[5]! 5 3 7 c15 := by
  refine ⟨maps11To15_5, by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 6 on 11 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 3, row sizes in `[2, 5)` and total
row size at most 7. -/
theorem extend11To15_6 : Extension c11[6]! 5 3 7 c15 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

private def maps12To15_0 : List Entry :=
  [⟨[2178, 1], 5, #[6, 10, 5, 2, 3, 1, 4, 11, 12, 8, 9, 13, 0, 7, 14]⟩,
   ⟨[1089, 2], 5, #[10, 6, 2, 5, 1, 3, 11, 4, 12, 8, 13, 9, 0, 7, 14]⟩,
   ⟨[656, 4], 5, #[4, 2, 6, 3, 11, 5, 1, 10, 9, 13, 8, 12, 0, 7, 14]⟩,
   ⟨[130, 5], 3, #[8, 7, 6, 3, 4, 2, 5, 9, 13, 10, 11, 12, 1, 14, 0]⟩,
   ⟨[608, 8], 5, #[2, 4, 3, 6, 5, 11, 10, 1, 9, 13, 12, 8, 0, 7, 14]⟩,
   ⟨[65, 10], 3, #[6, 9, 2, 7, 3, 5, 8, 4, 12, 11, 13, 10, 14, 1, 0]⟩,
   ⟨[2084, 16], 5, #[3, 1, 11, 4, 6, 10, 2, 5, 8, 12, 9, 13, 0, 7, 14]⟩,
   ⟨[96, 24], 3, #[2, 4, 5, 9, 7, 8, 6, 3, 10, 13, 12, 11, 14, 1, 0]⟩,
   ⟨[1048, 32], 5, #[1, 3, 4, 11, 10, 6, 5, 2, 8, 12, 13, 9, 0, 7, 14]⟩,
   ⟨[144, 36], 3, #[4, 2, 9, 5, 8, 7, 3, 6, 10, 13, 11, 12, 14, 1, 0]⟩,
   ⟨[266, 64], 5, #[5, 11, 1, 10, 2, 4, 6, 3, 13, 9, 12, 8, 0, 7, 14]⟩,
   ⟨[261, 128], 5, #[11, 5, 10, 1, 4, 2, 3, 6, 13, 9, 8, 12, 0, 7, 14]⟩,
   ⟨[2176, 257], 4, #[8, 6, 7, 2, 5, 3, 4, 9, 12, 11, 10, 13, 1, 14, 0]⟩,
   ⟨[1088, 258], 4, #[6, 8, 2, 7, 3, 5, 9, 4, 12, 11, 13, 10, 1, 14, 0]⟩,
   ⟨[2052, 528], 4, #[4, 2, 8, 5, 9, 7, 3, 6, 10, 13, 11, 12, 14, 1, 0]⟩,
   ⟨[1032, 544], 4, #[2, 4, 5, 8, 7, 9, 6, 3, 10, 13, 12, 11, 14, 1, 0]⟩]

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 0 on 12 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 2, row sizes in `[1, 5)` and total
row size at most 4. -/
theorem extend12To15_0 : Extension c12[0]! 5 2 4 c15 := by
  refine ⟨maps12To15_0, by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 1 on 12 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 2, row sizes in `[1, 5)` and total
row size at most 3. -/
theorem extend12To15_1 : Extension c12[1]! 5 2 3 c15 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 2 on 12 vertices there exists a list of relabeling entries certifying
the complete extension search into `c15` with root degree 2, row sizes in `[1, 5)` and total
row size at most 3. -/
theorem extend12To15_2 : Extension c12[2]! 5 2 3 c15 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
