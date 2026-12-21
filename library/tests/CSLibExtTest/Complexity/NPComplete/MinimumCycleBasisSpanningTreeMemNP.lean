/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Testing MINIMUM CYCLE BASIS SPANNING TREE membership

A triangle with its non-tree edge listed backwards meets the bound three exactly. Test that the
same verifier admits a short witness for this instance and rejects a truncated input and a zero
bound within its witness budget.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree
open MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
open Cslib.Complexity.Karp (edgeGraph)

private abbrev triangle (B : ℕ) : ShortestTotalPathLengthSpanningTreeInstance :=
  (3, [(0, 1), (1, 2), (2, 0)], B)

private theorem triangle_yes : minimumCycleBasisSpanningTreeDec (bitEncode (triangle 3)) = true := by
  classical
  let T := edgeGraph 3 [(0, 1), (1, 2)]
  have h₀ : T.Adj 0 1 := by simp [T, edgeGraph]
  have h₁ : T.Adj 1 2 := by simp [T, edgeGraph]
  have hc : T.Connected := by
    have reach (v : Fin 3) : T.Reachable 1 v := by
      fin_cases v
      · exact h₀.symm.reachable
      · rfl
      · exact h₁.reachable
    exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
  have hd : T.dist 0 2 = 2 := by
    have h := hc.dist_triangle (u := 0) (v := 1) (w := 2)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h₀, SimpleGraph.dist_eq_one_iff_adj.mpr h₁] at h
    have hn : T.dist 0 2 ≠ 0 := fun h => absurd (hc.dist_eq_zero_iff.mp h) (by decide)
    have hn' : T.dist 0 2 ≠ 1 := by rw [Ne, SimpleGraph.dist_eq_one_iff_adj]; simp [T, edgeGraph]
    omega
  simp only [minimumCycleBasisSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed triangle; decide, T, ?_, ?_, ?_⟩
  · change T ≤ edgeGraph 3 [(0, 1), (1, 2), (2, 0)]
    intro u v h
    simp [T, edgeGraph] at h ⊢
    tauto
  · have he : T.edgeSet = {s(0, 1), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp [T, edgeGraph]
    rw [SimpleGraph.isTree_iff_connected_and_card, he]
    exact ⟨hc, by simp⟩
  · change fundamentalCycleLength (edgeGraph 3 [(0, 1), (1, 2), (2, 0)]) T ≤ 3
    have hn : ¬T.Adj 0 2 := by simp [T, edgeGraph]
    have hg : (edgeGraph 3 [(0, 1), (1, 2), (2, 0)]).Adj 0 2 := by simp [edgeGraph]
    simp [fundamentalCycleLength, Fin.sum_univ_three, Finset.sum_filter, h₀, h₁, hn, hg, hd]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 3)).length ∧
      V (bitEncode (triangle 3), w) = true) ∧
    ∀ x ∈ [[true], bitEncode (triangle 0)], ∀ w : List Bool, w.length ≤ p.eval x.length →
      V (x, w) = false := by
  obtain ⟨p, V, hv, h⟩ := minimumCycleBasisSpanningTree_mem_NP
  refine ⟨p, V, hv, (h _).mp triangle_yes, ?_⟩
  intro x hx w hw
  by_contra! hn
  have ha := (h x).mpr ⟨w, hw, by simpa using hn⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have he : bitDecode (α := ShortestTotalPathLengthSpanningTreeInstance) [true] = none := rfl
    simp [minimumCycleBasisSpanningTreeDec, he] at ha
  · simp [minimumCycleBasisSpanningTreeDec, WellFormed, triangle] at ha

end CSLibExtTest.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP
