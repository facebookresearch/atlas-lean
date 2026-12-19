/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutTripartiteSimpleMaxCutTripartiteMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for SIMPLE MAX CUT on tripartite graphs

A triangle has a cut of size two. Thresholds above its edge count and threshold zero
are rejected, as are repeated edges, loops, reversed duplicates and invalid endpoints.
The NP certificate characterization is exercised in both directions.
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete

namespace SimpleMaxCutTripartiteTests

private def triangle (k : ℕ) : MaxCut.MaxCutInstance := (3, [(0, 1), (0, 2), (1, 2)], k)

private theorem triangle_yes : SimpleMaxCutTripartite.WellFormed (triangle 2) ∧
    MaxCut.MaxCutFeasible (triangle 2) := by
  have hwf : MaxCut.WellFormed (triangle 2) := by unfold MaxCut.WellFormed triangle; decide
  refine ⟨⟨hwf, ?_, by decide⟩, {0}, ?_, [(0, 1), (0, 2)], by decide, by decide, by decide⟩
  · exact ⟨SimpleGraph.Coloring.mk id fun h =>
      (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (0, 2), (1, 2)]).ne_of_adj h⟩
  · decide

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec (bitEncode (triangle 2)) = true := by
  classical
  simpa [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec] using triangle_yes

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec (bitEncode (triangle 4)) = false := by
  classical
  simp only [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, S, -, cut, hsub, hlen, -⟩
  have hc := hsub.length_le
  simp only [triangle, List.length_cons, List.length_nil] at hc hlen
  omega

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec (bitEncode (triangle 0)) = false := by
  classical
  simp [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec,
    SimpleMaxCutTripartite.WellFormed, triangle]

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec
    (bitEncode ((3, [(0, 1), (0, 1)], 1) : MaxCut.MaxCutInstance)) = false := by
  classical
  simp [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec,
    SimpleMaxCutTripartite.WellFormed, MaxCut.WellFormed]

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec
    (bitEncode ((3, [(0, 0)], 1) : MaxCut.MaxCutInstance)) = false := by
  classical
  simp [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec,
    SimpleMaxCutTripartite.WellFormed, MaxCut.WellFormed]

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec
    (bitEncode ((3, [(0, 1), (1, 0)], 1) : MaxCut.MaxCutInstance)) = false := by
  classical
  simp [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec,
    SimpleMaxCutTripartite.WellFormed, MaxCut.WellFormed]

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec
    (bitEncode ((3, [(0, 3)], 1) : MaxCut.MaxCutInstance)) = false := by
  classical
  simp [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec,
    SimpleMaxCutTripartite.WellFormed, MaxCut.WellFormed]

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec [] = false := by
  classical
  rfl

example : SimpleMaxCutTripartite.simpleMaxCutTripartiteDec
    (bitEncode ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1) :
      MaxCut.MaxCutInstance)) = false := by
  classical
  simp only [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨⟨-, hcolor, -⟩, -⟩
  have hclique : Pairwise fun v w : Fin 4 =>
      (Cslib.Complexity.Karp.edgeGraph 4
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).Adj v w := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;>
      simp_all [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have hc := hcolor.card_le_of_pairwise_adj id hclique
  simp only [Nat.card_fin] at hc
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (triangle 2)).length ∧
      R (bitEncode (triangle 2), w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (triangle 4)).length →
      R (bitEncode (triangle 4), w) = false) := by
  obtain ⟨p, R, hR, hiff⟩ := SimpleMaxCutTripartite.simpleMaxCutTripartite_mem_NP
  refine ⟨p, R, hR, (hiff _).mp ?_, ?_⟩
  · classical
    simpa [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec] using triangle_yes
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro h
    have hy := (hiff _).mpr ⟨w, hw, h⟩
    classical
    simp only [SimpleMaxCutTripartite.simpleMaxCutTripartiteDec, bitDecode_bitEncode,
      decide_eq_true_eq] at hy
    obtain ⟨-, S, -, cut, hsub, hlen, -⟩ := hy
    have hc := hsub.length_le
    simp only [triangle, List.length_cons, List.length_nil] at hc hlen
    omega

end SimpleMaxCutTripartiteTests
