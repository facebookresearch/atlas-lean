/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoringCircleGraphMemNP
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP

/-! # Certificates for crossing chords and rejection of malformed instances -/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoringCircleGraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoringCircleGraph
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph circleGraph_def)

example : (circleGraph [(1, 3), (0, 2)]).Adj 0 1 := by
  rw [circleGraph_def, SimpleGraph.fromRel_adj]
  decide

example : ¬ (circleGraph [(0, 1), (2, 3)]).Adj 0 1 := by
  rw [circleGraph_def, SimpleGraph.fromRel_adj]
  decide

private abbrev cross (k : ℕ) : GraphColoringCircleGraphInstance := ([(0, 2), (1, 3)], k)

private theorem two : graphColoringCircleGraphDec (bitEncode (cross 2)) = true := by
  apply (graphColoringCircleGraphDec_iff _).mpr
  refine ⟨cross 2, bitDecode_bitEncode _, by decide, by decide, by decide, by decide, ?_⟩
  simpa [cross] using (circleGraph (cross 2).1).colorable_of_fintype

private theorem one : graphColoringCircleGraphDec (bitEncode (cross 1)) = false := by
  rw [Bool.eq_false_iff, ne_eq, graphColoringCircleGraphDec_iff]
  rintro ⟨i, hi, -, -, -, -, hc⟩
  rw [bitDecode_bitEncode, Option.some.injEq] at hi
  subst i
  obtain ⟨c⟩ := hc
  have hadj : (circleGraph (cross 1).1).Adj 0 1 := by
    rw [circleGraph_def, SimpleGraph.fromRel_adj]
    decide
  exact c.valid hadj (Subsingleton.elim _ _)

-- The same verifier must distinguish the two budgets on the same chord list.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ k ∈ [1, 2], (∃ w, w.length ≤ p.eval (bitEncode (cross k)).length ∧
      R (bitEncode (cross k), w) = true) ↔ k = 2 := by
  obtain ⟨p, R, hR, h⟩ := graphColoringCircleGraph_mem_NP
  refine ⟨p, R, hR, fun k hk => ?_⟩
  rw [← h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp [one, two]

example : graphColoringCircleGraphDec [] = false := by
  rw [Bool.eq_false_iff, ne_eq, graphColoringCircleGraphDec_iff]
  rintro ⟨i, hi, -⟩
  change none = some i at hi
  contradiction

-- A repeated endpoint violates well-formedness even with enough colors.
example : graphColoringCircleGraphDec (bitEncode (([(0, 2), (2, 3)], 2) :
    GraphColoringCircleGraphInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, graphColoringCircleGraphDec_iff]
  rintro ⟨i, hi, -, hd, -⟩
  rw [bitDecode_bitEncode, Option.some.injEq] at hi
  subst i
  revert hd
  decide

-- Distinct raw payloads can both denote 2, even across the two endpoint lists.
open MetaMathlibExt.Complexity.NPComplete.BanksWinner in
example : nodupRaw true (delimit [false] ++ bitEncode [(2 : ℕ)]) = false := by
  have h : bitDecode (delimit [false] ++ bitEncode [(2 : ℕ)]) = some [(2 : ℕ), 2] := by decide
  rw [nodupRaw_nat h]
  decide

end CSLibExtTest.Complexity.NPComplete.GraphColoringCircleGraphMemNP
