/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestCircuitMemNP

/-!
# LONGEST CIRCUIT membership tests

The same polynomial-time verifier must accept a short witness for a weighted triangle and
reject all short witnesses for a two-step return, a repeated edge and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestCircuitMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LongestCircuit
open SimpleGraph

-- The first edge is stored backwards; vertex 3 is isolated. The total is exactly the bound.
private abbrev triangle : LongestCircuitInstance := (4, [(1, 0, 2), (1, 2, 4), (2, 0, 3)], 9)

private theorem triangle_yes : longestCircuitDec (bitEncode triangle) = true := by
  simp only [longestCircuitDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h₁ : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h₂ : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h₃ : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by unfold WellFormed; decide, 0, .cons h₁ (.cons h₂ (.cons h₃ .nil)), ?_, ?_⟩
  · simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
  · simp only [Walk.edges_cons, Walk.edges_nil]
    decide

-- Going out and back meets the bound in weight but is not a simple cycle.
private abbrev single : LongestCircuitInstance := (2, [(0, 1, 7)], 14)

private theorem single_no : longestCircuitDec (bitEncode single) = false := by
  simp only [longestCircuitDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, v, p, hc, -⟩
  have h : p.length ≤ 2 := by simpa [single] using hc.length_le_natCard
  exact absurd hc.three_le_length (by omega)

-- An ordered pair with two different weights is still a duplicate.
private abbrev repeated : LongestCircuitInstance :=
  (4, (1, 0, 7) :: triangle.2.1, 9)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode triangle).length ∧ R (bitEncode triangle, w) = true) ∧
    (∀ x ∈ [bitEncode single, bitEncode repeated, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hp, h⟩ := longestCircuit_mem_NP
  refine ⟨p, R, hp, (h _).mp triangle_yes, fun x hx w hw => ?_⟩
  have hn : longestCircuitDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact single_no
    · have bad : ¬WellFormed repeated := by unfold WellFormed; decide
      simp [longestCircuitDec, bad]
    · rfl
  exact Bool.eq_false_iff.mpr fun hr => Bool.false_ne_true (hn.symm.trans ((h x).mpr ⟨w, hw, hr⟩))

end CSLibExtTest.Complexity.NPComplete.LongestCircuitMemNP
