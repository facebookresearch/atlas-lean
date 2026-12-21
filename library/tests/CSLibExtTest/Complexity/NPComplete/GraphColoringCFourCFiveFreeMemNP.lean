/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.GraphColoringCFourCFiveFreeMemNP
import Mathlib.Tactic.FinCases

/-! # Tests for the sparse induced-cycle check -/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree

open MetaMathlibExt.BitstringEncoding

example : graphColoringCFourCFiveFreeDec ∈ Cslib.Complexity.NP :=
  graphColoringCFourCFiveFree_mem_NP

-- Both ends of an edge must be eligible: 1 and 3 occur only as second endpoints.
example : Matches (SimpleGraph.cycleGraph 4) [(0, 1), (2, 1), (2, 3), (0, 3)] := by
  refine ⟨Fin.val, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Endpoint]
  · intro i j
    unfold Linked
    fin_cases i <;> fin_cases j <;> decide

-- The empty edge list yields no candidates regardless of the number of isolated vertices.
example (n K : ℕ) : Restriction (bitEncode (n, ([] : List (ℕ × ℕ)), K)) ↔ 0 < K ∧ K ≤ n := by
  have h (k : ℕ) : ¬ Matches (SimpleGraph.cycleGraph (k + 1)) [] := by
    rintro ⟨f, hf, -⟩
    simpa [Endpoint] using hf 0
  change Restriction (delimit (bitEncode n) ++ (delimit [] ++ bitEncode K)) ↔ _
  simp only [Restriction, Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame_delimit]
  change (0 < Computability.decodeNat (Computability.encodeNat K) ∧
    Computability.decodeNat (Computability.encodeNat K) ≤
      Computability.decodeNat (Computability.encodeNat n)) ∧
    ¬ Matches (SimpleGraph.cycleGraph 4) [] ∧ ¬ Matches (SimpleGraph.cycleGraph 5) [] ↔ _
  rw [Computability.decode_encodeNat, Computability.decode_encodeNat]
  exact ⟨And.left, fun hb => ⟨hb, h 3, h 4⟩⟩

-- Two different payloads for the same binary endpoint must compare by value.
example : edges (delimit (delimit [false] ++ []) ++ delimit (delimit [] ++ [false, true])) =
    [(2, 0), (0, 2)] := by decide

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree
