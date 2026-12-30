/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthChordalGraphsMemNP

/-!
# Certificate tests for PATHWIDTH OF CHORDAL GRAPHS

The verifier accepts some bounded witness on every encoding of a yes-instance, and rejects every
bounded witness for the square with bound `2`, which has pathwidth `2` but is not chordal, and for
a single vertex with bound `0`, which is not positive.
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthChordalGraphsMemNP

open SimpleGraph
open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

example : pathwidthChordalGraphsDec ∈ Cslib.Complexity.NP :=
  pathwidthChordalGraphs_mem_NP

private def square : PathwidthChordalGraphsInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)

/-- The square contains the cycle of length four as an induced subgraph. -/
private theorem square_not_chordal : (cycleGraph 4).IsIndContained (Graph square) :=
  ⟨{ toFun := id
     inj' := fun _ _ h => h
     map_rel_iff' := by
       intro a b
       fin_cases a <;> fin_cases b <;>
         simp [cycleGraph_adj, square, Graph, Cslib.Complexity.Karp.edgeGraph] <;> decide }⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ (x : List Bool) (i : PathwidthChordalGraphsInstance), bitDecode x = some i →
      WellFormed i → PathwidthChordalGraphsFeasible i →
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ i ∈ [square, (1, [], 0)], ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length →
      R (bitEncode i, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := pathwidthChordalGraphs_mem_NP
  refine ⟨p, R, hR, fun x i hx hw hf => (h x).1 ?_, fun i hi w hlen => ?_⟩
  · simp [pathwidthChordalGraphsDec, hx, hw, hf]
  · rw [← Bool.not_eq_true]
    intro hp
    have ha := (h _).2 ⟨w, hlen, hp⟩
    simp only [pathwidthChordalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha.1.2.1 4 le_rfl square_not_chordal
    · exact absurd ha.1.2.2 (by decide)

end CSLibExtTest.Complexity.NPComplete.PathwidthChordalGraphsMemNP
