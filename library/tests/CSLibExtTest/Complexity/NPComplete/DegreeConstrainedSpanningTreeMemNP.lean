/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeMemNP
import Mathlib.Tactic.FinCases

/-!
# DEGREE-CONSTRAINED SPANNING TREE NP membership tests

The tests take the path `0 - 1 - 2`. With degree bound `2` it is a yes-instance: the path is its
own spanning tree. With degree bound `1` it is a no-instance: its only spanning tree is the path,
whose middle vertex has two edges. They extract the verifier that NP membership provides, which
accepts a short certificate of the first instance and none of the second.

The fixture `path` and the proofs that the path is accepted with degree bound `2` and rejected
with degree bound `1` are adapted from the private `path`, `path_connected` and `path_feasible` and
the examples of `CSLibExtTest.Complexity.NPComplete.DegreeConstrainedSpanningTreeDefs`, and the
extraction of the verifier from the last example of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DegreeConstrainedSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree

-- The path `0 - 1 - 2` with degree bound `K`.
private abbrev path (K : ℕ) : DegreeConstrainedSpanningTreeInstance := (3, [(0, 1), (1, 2)], K)

private theorem path_wellFormed (K : ℕ) : WellFormed (path K) := by
  refine ⟨show 0 < 3 by decide, show [(0, 1), (1, 2)].Nodup by decide, ?_⟩
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact show 0 < 3 ∧ 1 < 3 ∧ 0 ≠ 1 ∧ (1, 0) ∉ [(0, 1), (1, 2)] by decide
  · exact show 1 < 3 ∧ 2 < 3 ∧ 1 ≠ 2 ∧ (2, 1) ∉ [(0, 1), (1, 2)] by decide

private theorem path_two_accepted :
    degreeConstrainedSpanningTreeDec (bitEncode (path 2)) = true := by
  classical
  simp only [degreeConstrainedSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨path_wellFormed 2, [(0, 1), (1, 2)], List.Sublist.refl _, by decide, rfl, ?_, ?_⟩
  · have h01 : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1 :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl (by simp)⟩
    have h12 : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2 :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl (by simp)⟩
    have hr : ∀ x : Fin 3, (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Reachable x 0 := by
      intro x
      fin_cases x
      · rfl
      · exact h01.reachable.symm
      · exact (h01.reachable.trans h12.reachable).symm
    exact ⟨fun a b => (hr a).trans (hr b).symm⟩
  · rintro v - ⟨D, hD, hlen, -⟩
    have := hD.length_le
    simp at hlen this
    omega

private theorem path_one_rejected :
    degreeConstrainedSpanningTreeDec (bitEncode (path 1)) = false := by
  classical
  simp only [degreeConstrainedSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, T, hT, -, hlen, -, hdeg⟩
  have hTE : T = [(0, 1), (1, 2)] := hT.eq_of_length (by simpa using hlen)
  subst hTE
  exact hdeg 1 (by decide) ⟨[(0, 1), (1, 2)], List.Sublist.refl _, rfl, by simp⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (path 2)).length ∧
      R (bitEncode (path 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (path 1)).length →
      R (bitEncode (path 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := degreeConstrainedSpanningTree_mem_NP
  refine ⟨p, R, hR, (h _).mp path_two_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (path 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [path_one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DegreeConstrainedSpanningTreeMemNP
