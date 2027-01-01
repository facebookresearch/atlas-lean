/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionMemNP

/-! # Tests for the membership of BALANCED 2-INTERVAL GRAPH RECOGNITION in NP -/

namespace CSLibExtTest.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition

example : balancedTwoIntervalGraphRecognitionDec ∈ Cslib.Complexity.NP :=
  balancedTwoIntervalGraphRecognition_mem_NP

private abbrev code (n : ℕ) (E : List (ℕ × ℕ)) : List Bool :=
  bitEncode ((n, E) : BalancedTwoIntervalGraphRecognitionInstance)

/-- The vertices `0` and `1` share the points `0` and `1`. Every other vertex `v` has the points
`2 v` and `2 v + 1` for itself. -/
private theorem feasible_edge (n : ℕ) :
    BalancedTwoIntervalGraphRecognitionFeasible (n, [(0, 1)]) := by
  let f (v : Fin n) (j : Fin 2) : ℕ := (if v.val ≤ 1 then 0 else 2 * v.val) + j.val
  refine ⟨fun v j => f v j, fun v j => f v j, fun _ _ => le_rfl, fun v => by simp [f],
    fun _ => by simp, fun u v huv => ?_⟩
  have meet : ((⋃ j, Set.Icc (f u j : ℝ) (f u j)) ∩ ⋃ j, Set.Icc (f v j : ℝ) (f v j)).Nonempty ↔
      ∃ j k, f u j = f v k := by
    simp [Set.Nonempty, eq_comm]
  have hne := Fin.val_ne_of_ne huv
  rw [meet]
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, huv,
    not_false_eq_true, true_and, List.mem_singleton, Prod.mk.injEq, f]
  constructor
  · intro h
    exact ⟨0, 0, by split_ifs <;> omega⟩
  · rintro ⟨j, k, h⟩
    split_ifs at h <;> omega

/-- The binary vertex count may be exponential in the length of the input. -/
private theorem accepts_sparse :
    balancedTwoIntervalGraphRecognitionDec (code (2 ^ 40) [(0, 1)]) = true := by
  simp [balancedTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, WellFormed, feasible_edge]

/-- Listing an edge twice gives a malformed instance. -/
private theorem rejects_repeated :
    balancedTwoIntervalGraphRecognitionDec (code 2 [(0, 1), (0, 1)]) = false := by
  simp [balancedTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, WellFormed]

private theorem rejects_undecodable : balancedTwoIntervalGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := BalancedTwoIntervalGraphRecognitionInstance) [true] = none := rfl
  simp [balancedTwoIntervalGraphRecognitionDec, h]

-- One polynomial-time verifier with one polynomial bound accepts a certificate for the sparse
-- graph, and accepts no certificate within the bound for the two rejected inputs.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (code (2 ^ 40) [(0, 1)]).length ∧ V (code (2 ^ 40) [(0, 1)], w)) ∧
    ∀ x ∈ [code 2 [(0, 1), (0, 1)], [true]], ∀ w, w.length ≤ p.eval x.length → ¬V (x, w) := by
  obtain ⟨p, V, hV, h⟩ := balancedTwoIntervalGraphRecognition_mem_NP
  refine ⟨p, V, hV, (h _).mp accepts_sparse, fun x hx w hw hc => ?_⟩
  have hx' := (h x).mpr ⟨w, hw, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp [rejects_repeated] at hx'
  · simp [rejects_undecodable] at hx'

end CSLibExtTest.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionMemNP
