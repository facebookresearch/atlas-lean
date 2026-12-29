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
/-- For representative 18 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_18 : Extension c16[18]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 19 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_19 : Extension c16[19]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 20 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_20 : Extension c16[20]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 21 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_21 : Extension c16[21]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 22 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_22 : Extension c16[22]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Enumerate candidate rows and check relabelings at the surviving leaves.
set_option maxRecDepth 10000 in
/-- For representative 23 on 16 vertices there exists a list of relabeling entries certifying
the complete extension search into `c20` with root degree 3, row sizes in `[2, 6)` and total
row size at most 8. -/
theorem extend16To20_23 : Extension c16[23]! 6 3 8 c20 := by
  refine ⟨[], by decide +kernel, ?_⟩
  apply CoveredRange.single
  decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
