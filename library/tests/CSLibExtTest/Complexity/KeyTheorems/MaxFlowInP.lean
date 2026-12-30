/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.KeyTheorems.MaxFlowInP
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for max flow in P

Tests covered in this file:
- Public statement check for `max_flow_in_p`.
- Accepting and rejecting instances on a network with parallel edges (`maxFlowDec` and
  `maxFlowAlgo`).
- Degenerate empty-edge instances for target `K = 0` (accepted) and `K = 1` (rejected).
- Large vertex-count instance with isolated vertices (`n = 1000000`).
- Malformed and ill-formed inputs: undecodable empty bitstring, equal terminals `s = t`,
  a self-loop edge, and an out-of-range vertex endpoint.
- Well-formedness checks `wfCheck` on a valid encoded instance and on a self-loop instance.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.MaxFlowInP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP

/-- Public statement check for `max_flow_in_p`. -/
example : maxFlowDec ∈ MetaMathlibExt.ComplexityTheory.P :=
  max_flow_in_p

private theorem parallel_accepts :
    maxFlowDec (bitEncode (3, [(0, 1, 2), (0, 1, 3), (1, 2, 4)], 0, 2, 4)) = true := by
  classical
  simp only [maxFlowDec_eq, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by decide, by decide, by decide, by decide, [2, 2, 4], rfl, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < 3 := hj
    interval_cases j <;> decide
  · intro v hv h0 h2
    have hv1 : v = 1 := by omega
    subst hv1
    decide
  · decide

private theorem parallel_rejects :
    maxFlowDec (bitEncode (3, [(0, 1, 2), (0, 1, 3), (1, 2, 4)], 0, 2, 5)) = false := by
  classical
  simp only [maxFlowDec_eq, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, -, -, flow, -, hcap, hcons, hval⟩
  have h2 : flow.getD 2 0 ≤ 4 := hcap 2 (by decide)
  have hc : (Finset.range 3).sum (fun j =>
      if ([(0, 1, 2), (0, 1, 3), (1, 2, 4)].getD j (0, 0, 0)).2.1 = 1 then flow.getD j 0 else 0) =
    (Finset.range 3).sum (fun j =>
      if ([(0, 1, 2), (0, 1, 3), (1, 2, 4)].getD j (0, 0, 0)).1 = 1 then flow.getD j 0 else 0) :=
    hcons 1 (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, List.getD_cons_zero, List.getD_cons_succ] at h2 hc hval
  norm_num at h2 hc hval
  omega

/-- `maxFlowDec` accepts parallel arcs `(0,1,2)`, `(0,1,3)` followed by `(1,2,4)` for target `4`. -/
example : maxFlowDec (bitEncode (3, [(0, 1, 2), (0, 1, 3), (1, 2, 4)], 0, 2, 4)) = true :=
  parallel_accepts

/-- `maxFlowAlgo` accepts parallel arcs `(0,1,2)`, `(0,1,3)` followed by `(1,2,4)` for target `4`. -/
example : maxFlowAlgo (bitEncode (3, [(0, 1, 2), (0, 1, 3), (1, 2, 4)], 0, 2, 4)) = true := by
  rw [← congrFun maxFlowDec_eq_maxFlowAlgo]
  exact parallel_accepts

/-- `maxFlowDec` rejects parallel arcs `(0,1,2)`, `(0,1,3)` followed by `(1,2,4)` for target `5`. -/
example : maxFlowDec (bitEncode (3, [(0, 1, 2), (0, 1, 3), (1, 2, 4)], 0, 2, 5)) = false :=
  parallel_rejects

/-- `maxFlowAlgo` rejects parallel arcs `(0,1,2)`, `(0,1,3)` followed by `(1,2,4)` for target `5`. -/
example : maxFlowAlgo (bitEncode (3, [(0, 1, 2), (0, 1, 3), (1, 2, 4)], 0, 2, 5)) = false := by
  rw [← congrFun maxFlowDec_eq_maxFlowAlgo]
  exact parallel_rejects

/-- Degenerate empty edge list with zero target is accepted. -/
example : maxFlowDec (bitEncode (2, ([] : List (ℕ × ℕ × ℕ)), 0, 1, 0)) = true := by
  classical
  simp only [maxFlowDec_eq, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp, by decide, by decide, by decide, [], rfl, by simp, by simp, by simp⟩

/-- Degenerate empty edge list with positive target is rejected. -/
example : maxFlowDec (bitEncode (2, ([] : List (ℕ × ℕ × ℕ)), 0, 1, 1)) = false := by
  classical
  simp only [maxFlowDec_eq, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, -, -, flow, -, -, -, hval⟩
  simp at hval

/-- Large vertex count (`n = 1000000`) with isolated intermediate vertices is accepted. -/
example : maxFlowDec (bitEncode (1000000, [(0, 999999, 7)], 0, 999999, 7)) = true := by
  classical
  simp only [maxFlowDec_eq, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by decide, by decide, by decide, by decide, [7], rfl, ?_, ?_, by decide⟩
  · intro j hj
    have hj' : j < 1 := hj
    have hj0 : j = 0 := by omega
    subst hj0
    decide
  · intro v hv h0 h9
    simp [h0.symm, h9.symm]

/-- Undecodable empty bitstring is rejected. -/
example : maxFlowDec [] = false := by
  have h : bitDecode (α := ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) [] = none := rfl
  simp [maxFlowDec_eq, h]

/-- Equal source and sink (`s = t`) is rejected. -/
example : maxFlowDec (bitEncode (2, [(0, 1, 5)], 0, 0, 0)) = false := by
  classical
  simp [maxFlowDec_eq, bitDecode_bitEncode]

/-- Self-loop edge `(0, 0, 5)` violates well-formedness and is rejected. -/
example : maxFlowDec (bitEncode (2, [(0, 0, 5)], 0, 1, 0)) = false := by
  classical
  simp [maxFlowDec_eq, bitDecode_bitEncode]

/-- Out-of-range vertex endpoint `2 ≥ n` violates well-formedness and is rejected. -/
example : maxFlowDec (bitEncode (2, [(0, 2, 5)], 0, 1, 0)) = false := by
  classical
  simp [maxFlowDec_eq, bitDecode_bitEncode]

/-- `wfCheck` accepts an encoded instance with valid edge `(0, 1, 5)`. -/
example : wfCheck (bitEncode (2, [(0, 1, 5)], 0, 1, 3)) = true := by decide

/-- `wfCheck` rejects an encoded instance with self-loop `(0, 0, 5)`. -/
example : wfCheck (bitEncode (2, [(0, 0, 5)], 0, 1, 3)) = false := by decide

end CSLibExtTest.Complexity.KeyTheorems.MaxFlowInP
