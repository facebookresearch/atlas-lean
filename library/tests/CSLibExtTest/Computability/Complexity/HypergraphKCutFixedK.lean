/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.HypergraphKCutFixedK

namespace CSLibExtTest.HypergraphKCutFixedK

open MathlibExt.Complexity.HypergraphKCutFixedKAMR29Problem0056Wanted
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Input := ℕ × List (List ℕ × ℕ) × ℕ

example (k : ℕ) : hypergraphKCutDec k ∈ P := hypergraphKCutInP_holds k

example (k : ℕ) : hypergraphKCutDec k [] = false := rfl

-- The empty vertex set has a partition into zero parts. An empty edge costs nothing.
example : hypergraphKCutDec 0 (bitEncode ((0, [([], 7)], 0) : Input)) = true := by
  simp only [hypergraphKCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp, fun _ => 0, by simp, by simp, by simp⟩

-- Validate labels even when all costs are zero.
example : hypergraphKCutDec 1 (bitEncode ((1, [([1], 0)], 0) : Input)) = false := by
  simp [hypergraphKCutDec]

-- One isolated vertex can supply the second part even with a binary vertex count.
example : hypergraphKCutDec 2 (bitEncode ((2 ^ 100, [([0, 1], 9)], 0) : Input)) = true := by
  simp only [hypergraphKCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp, fun i => if i = 2 then 1 else 0, fun i _ => ?_, ?_, by simp⟩
  · dsimp only
    split <;> decide
  · intro j hj
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

-- Two identical edge records must both be paid for, and equality with the budget suffices.
example (b : ℕ) : hypergraphKCutDec 2
    (bitEncode ((2, [([0, 1], 3), ([0, 1], 3)], b) : Input)) = true ↔ 6 ≤ b := by
  simp only [hypergraphKCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨_, f, _, h, hc⟩
    obtain ⟨i, hi, hi'⟩ := h 0 (by decide)
    obtain ⟨j, hj, hj'⟩ := h 1 (by decide)
    have hn : f 0 ≠ f 1 := by
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
        rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> omega
    simpa [hn] using hc
  · intro hb
    exact ⟨by simp, id, fun _ h => h, fun j hj => ⟨j, hj, rfl⟩, by simpa using hb⟩

end CSLibExtTest.HypergraphKCutFixedK
