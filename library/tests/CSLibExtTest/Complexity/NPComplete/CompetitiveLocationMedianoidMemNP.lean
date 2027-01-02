/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CompetitiveLocationMedianoidMemNP

/-! # Tests for medianoid certificates -/

namespace CSLibExtTest.Complexity.NPComplete.CompetitiveLocationMedianoidMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid

-- A facility at 0 serves both customers in its component, even though the old facility at
-- 2 is unreachable. The record for 1 takes the edge in reverse and depends on the one for 0.
private abbrev network : CompetitiveLocationMedianoidInstance :=
  (3, [(0, 1, 7)], [3, 5, 11], [2], 1, 8)

private theorem accepted : competitiveLocationMedianoidDec (bitEncode network) = true := by
  simp only [competitiveLocationMedianoidDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply sound (c := ([0], [8, 8, 0], [(0, 0), (1, 7)]))
  simp [check, WellFormed, endpoints, potential, customers, joins]

-- Leaving out the customer at 1 leaves the captured weight 3, below the target 8.
example : ¬ check network ([0], [8, 8, 0], [(0, 0)]) := by
  simp [check, network]

-- Equal labels do not certify a strict victory, even if the parent step is correct.
example : ¬ customers network [0] [7, 7, 0] [(0, 0), (1, 7)] := by
  simp [customers]

-- A potential that drops by more than the edge length is invalid.
example : ¬ potential network [8, 0, 0] := by
  simp [potential]

-- Duplicate endpoints are malformed even when the two lengths disagree.
example : ¬ WellFormed ((2, [(0, 1, 2), (0, 1, 3)], [1, 1], [], 0, 0) :
    CompetitiveLocationMedianoidInstance) := by
  simp [WellFormed, endpoints]

-- No customers and no facilities: the empty certificate reaches the target weight 0.
example : check (0, [], [], [], 0, 0) ([], [], []) := by
  simp [check, WellFormed, endpoints, potential, customers]

-- The extracted verifier has a short accepting certificate for the disconnected example.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode network).length ∧
      R (bitEncode network, w) = true := by
  obtain ⟨p, R, hR, h⟩ := competitiveLocationMedianoid_mem_NP
  exact ⟨p, R, hR, (h _).mp accepted⟩

end CSLibExtTest.Complexity.NPComplete.CompetitiveLocationMedianoidMemNP
