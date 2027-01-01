/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsMemNP

/-!
# Certificate tests for SIMPLE MAX CUT for undirected path graphs

The verifier works on every encoding of a yes-instance, and rejects bounded witnesses for a single
edge with bound `2`, for a bound of `0`, and for an edge listed in both orientations.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsMemNP

open MetaMathlibExt BitstringEncoding Complexity.NPComplete
open SimpleMaxCutUndirectedPathGraphs
open MaxCut (MaxCutInstance MaxCutFeasible)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ (x : List Bool) (i : MaxCutInstance), bitDecode x = some i →
      WellFormed i → MaxCutFeasible i →
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ i ∈ ([(2, [(0, 1)], 2), (2, [(0, 1)], 0), (2, [(0, 1), (1, 0)], 1)] :
        List MaxCutInstance),
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := simpleMaxCutUndirectedPathGraphs_mem_NP
  refine ⟨p, R, hR, fun x i hx hw hf => (h x).1 ?_, fun i hi w hlen => ?_⟩
  · simp [simpleMaxCutUndirectedPathGraphsDec, hx, hw, hf]
  · rw [← Bool.not_eq_true]
    intro hp
    have ha := (h _).2 ⟨w, hlen, hp⟩
    simp only [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode,
      decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · obtain ⟨-, -, cut, hsub, hK, -⟩ := ha.2
      have := hsub.length_le
      simp only [List.length_cons, List.length_nil] at this hK
      omega
    · exact absurd ha.1.2.2 (by decide)
    · exact ha.1.1.2 (0, 1) (by decide) |>.2.2.2 (by decide)

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsMemNP
