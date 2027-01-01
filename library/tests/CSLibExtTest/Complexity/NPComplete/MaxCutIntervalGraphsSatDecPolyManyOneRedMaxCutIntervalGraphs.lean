/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxCutIntervalGraphsSatDecPolyManyOneRedMaxCutIntervalGraphs
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Tactic.FinCases

/-!
# Tests for MAX CUT on interval graphs

The reduction accepts a satisfiable formula and rejects conflicting unit clauses.
A triangle has a cut of size two. Its three edges cannot all cross a cut.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MaxCutIntervalGraphsSatDecPolyManyOneRedMaxCutIntervalGraphs

open MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs
open MetaMathlibExt.BitstringEncoding (bitEncode)

private abbrev triangle (k : ℕ) : MaxCutIntervalGraphsInstance :=
  (3, [(0, 1), (0, 2), (1, 2)], k)

private theorem triangle_wellFormed (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 3) :
    WellFormed (triangle k) := by
  have hsimple : MetaMathlibExt.Complexity.NPComplete.MaxCut.WellFormed (triangle k) := by
    dsimp only [MetaMathlibExt.Complexity.NPComplete.MaxCut.WellFormed, triangle]
    refine ⟨by decide, ?_⟩
    rintro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  refine ⟨hsimple, ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, ?_⟩, h₁, h₂⟩
  intro u v huv
  have h : (Set.Icc (0 : ℝ) 0 ∩ Set.Icc (0 : ℝ) 0).Nonempty :=
    ⟨0, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  apply iff_of_true _ h
  fin_cases u <;> fin_cases v <;> first
    | exact (huv rfl).elim
    | simp [triangle, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

example : maxCutIntervalGraphsDec (bitEncode (triangle 2)) = true := by
  classical
  rw [maxCutIntervalGraphsDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨triangle_wellFormed 2 (by decide) (by decide), {0}, ?_,
    [(0, 1), (0, 2)], by decide, by decide, ?_⟩
  · simp
  · intro e he
    simp at he
    rcases he with rfl | rfl <;> decide

example : maxCutIntervalGraphsDec (bitEncode (triangle 3)) = false := by
  classical
  rw [maxCutIntervalGraphsDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, S, _, cut, hsub, hlen, hcross⟩
  have hfull : cut = (triangle 3).2.1 := hsub.eq_of_length (by
    have h := hsub.length_le
    change cut.length ≤ 3 at h
    change 3 ≤ cut.length at hlen
    exact Nat.le_antisymm h hlen)
  subst cut
  have h01 := hcross (0, 1) (by decide)
  have h02 := hcross (0, 2) (by decide)
  have h12 := hcross (1, 2) (by decide)
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;>
    simp_all

private def satisfiable : Cslib.CookLevin.CNF := [[(0, true), (1, false)], [(1, true)]]

private def conflicting : Cslib.CookLevin.CNF := [[(0, true)], [(0, false)]]

open Cslib.CookLevin (encodeCNF satDec CNFSat) in
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maxCutIntervalGraphsDec (f (encodeCNF satisfiable)) = true ∧
    maxCutIntervalGraphsDec (f (encodeCNF conflicting)) = false ∧
    maxCutIntervalGraphsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maxCutIntervalGraphs
  have hy : CNFSat satisfiable := by
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp [satisfiable] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  have hn : ¬ CNFSat conflicting := by
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hm, h₁⟩ := hv [(0, true)] (by simp [conflicting])
    obtain ⟨y, c, hm', h₂⟩ := hv [(0, false)] (by simp [conflicting])
    simp at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hm'
    simp_all
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h (encodeCNF satisfiable)]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).2 hy
  · rw [← h (encodeCNF conflicting), Bool.eq_false_iff, ne_eq,
      Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact hn
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

-- Every output of the reduction encodes an instance whose graph is an interval graph.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x, ∃ i : MaxCutIntervalGraphsInstance, f x = bitEncode i ∧
      MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion.IsIntervalGraph
        (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) := by
  obtain ⟨f, hf, -, h⟩ := exists_satDec_reduction_isIntervalGraph
  exact ⟨f, hf, h⟩

end MaxCutIntervalGraphsSatDecPolyManyOneRedMaxCutIntervalGraphs
end CSLibExtTest.Complexity.NPComplete
