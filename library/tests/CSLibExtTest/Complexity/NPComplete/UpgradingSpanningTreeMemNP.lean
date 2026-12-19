/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeMemNP

/-!
# Checks for the UPGRADING SPANNING TREE verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UpgradingSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree

-- A selected edge with one upgraded endpoint pays the middle price. An unselected
-- edge contributes zero even if both endpoints are upgraded.
example : weightRow (bitEncode (([(0, 1)], [1]) : List (ℕ × ℕ) × List ℕ))
    (bitEncode ((0, 1, 9, 5, 2) : Edge)) (bitEncode (5 : ℕ)) = true := by decide

example : weightRow (bitEncode (([(0, 1)], [1, 2]) : List (ℕ × ℕ) × List ℕ))
    (bitEncode ((1, 2, 9, 5, 2) : Edge)) (bitEncode (0 : ℕ)) = true := by decide

-- A total that could be obtained by skipping the first entry must fail.
example : total (bitEncode ((7, [4, 7]) : Bill)) = false := by
  rw [Bool.eq_false_iff, ne_eq, total_encode]
  decide

example : total (bitEncode ((0, []) : Bill)) = true := (total_encode _ _).mpr rfl

-- Extract the polynomial verifier and check its behaviour on a malformed graph and
-- an incomplete frame. Neither can have an accepting witness within the bound.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ x ∈ [[true], bitEncode ((2, [(0, 1, 2, 1, 0)], [1], 1, 1) : UpgradingSpanningTreeInstance)],
        ∀ y : List Bool, y.length ≤ p.eval x.length → R (x, y) = false := by
  obtain ⟨p, R, hr, h⟩ := upgradingSpanningTree_mem_NP
  refine ⟨p, R, hr, fun x hx y hy => Bool.eq_false_iff.mpr fun hv => ?_⟩
  have ha := (h x).mpr ⟨y, hy, hv⟩
  have hd : bitDecode (α := UpgradingSpanningTreeInstance) [true] = none := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [upgradingSpanningTreeDec, hd, WellFormed] at ha

end CSLibExtTest.Complexity.NPComplete.UpgradingSpanningTreeMemNP
