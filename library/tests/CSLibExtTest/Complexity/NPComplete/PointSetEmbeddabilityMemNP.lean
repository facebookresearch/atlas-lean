/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PointSetEmbeddabilityMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for planar point-set embeddability in NP

The verifier has a bounded certificate for a graph drawn with an isolated point off its edge.
It rejects a collinear triangle, a duplicate-point instance, and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.PointSetEmbeddabilityMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability
open MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman (point toInt)

private abbrev oneEdge : PointSetEmbeddabilityInstance :=
  ([(0, 1)], [((0, 1), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0))])

private abbrev repeatedPoint : PointSetEmbeddabilityInstance :=
  ([(0, 1)], [((0, 1), (0, 0)), ((1, 0), (0, 0)), ((0, 1), (0, 0))])

private theorem oneEdge_adj {v w : Fin 3} (h : (Graph oneEdge).Adj v w) :
    (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  revert h
  fin_cases v <;> fin_cases w <;> decide

private theorem oneEdge_yes : pointSetEmbeddabilityDec (bitEncode oneEdge) = true := by
  simp only [pointSetEmbeddabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, Equiv.refl _, ?_, ?_⟩
  · norm_num [WellFormed, oneEdge, point, toInt, List.nodup_cons]
  · intro v w x y hvw hxy hne
    exfalso
    apply hne
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := oneEdge_adj hvw <;>
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := oneEdge_adj hxy <;>
      first | rfl | exact Set.pair_comm _ _
  · intro v w u hvw hu
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := oneEdge_adj hvw <;>
      fin_cases u
    all_goals
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | obtain ⟨t, -, -, -, hy⟩ := hu
        norm_num [position, Equiv.refl_apply, oneEdge, point, toInt, id_eq] at hy

private theorem repeatedPoint_no : pointSetEmbeddabilityDec (bitEncode repeatedPoint) = false := by
  simp only [pointSetEmbeddabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  simpa [WellFormed, repeatedPoint, List.nodup_cons] using h.1.1

private abbrev collinearTriangle : PointSetEmbeddabilityInstance :=
  ([(0, 1), (0, 2), (1, 2)], [((0, 1), (0, 0)), ((0, 0), (0, 0)), ((1, 0), (0, 0))])

private theorem collinearTriangle_adj {v w : Fin 3} (h : v ≠ w) :
    (Graph collinearTriangle).Adj v w := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨h, ?_⟩
  fin_cases v <;> fin_cases w <;> first | contradiction | decide

private theorem collinearTriangle_no :
    pointSetEmbeddabilityDec (bitEncode collinearTriangle) = false := by
  simp only [pointSetEmbeddabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, -, hvertex⟩
  obtain ⟨a, ha⟩ := σ.surjective (0 : Fin 3)
  obtain ⟨b, hb⟩ := σ.surjective (1 : Fin 3)
  obtain ⟨c, hc⟩ := σ.surjective (2 : Fin 3)
  have hac : a ≠ c := by
    intro h
    rw [h, hc] at ha
    exact (by decide : (2 : Fin 3) ≠ 0) ha
  have hm : position collinearTriangle (σ b) ∈
      SimpleGraph.Segment (position collinearTriangle (σ a))
        (position collinearTriangle (σ c)) := by
    rw [ha, hb, hc]
    refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩ <;>
      norm_num [position, collinearTriangle, point, toInt]
  rcases hvertex b (collinearTriangle_adj hac) hm with he | he
  · rw [he, ha] at hb
    exact (by decide : (0 : Fin 3) ≠ 1) hb
  · rw [he, hc] at hb
    exact (by decide : (2 : Fin 3) ≠ 1) hb

example :
    ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode oneEdge).length ∧ R (bitEncode oneEdge, w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode repeatedPoint).length → R (bitEncode repeatedPoint, w) =
        false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode collinearTriangle).length →
        R (bitEncode collinearTriangle, w) = false) ∧
      ∀ w, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, hspec⟩ := pointSetEmbeddability_mem_NP
  refine ⟨p, R, hR, (hspec _).1 oneEdge_yes, ?_, ?_, ?_⟩
  · intro w hw
    cases h : R (bitEncode repeatedPoint, w)
    · rfl
    · have hh := (hspec _).2 ⟨w, hw, h⟩
      simp [repeatedPoint_no] at hh
  · intro w hw
    cases h : R (bitEncode collinearTriangle, w)
    · rfl
    · have hh := (hspec _).2 ⟨w, hw, h⟩
      simp [collinearTriangle_no] at hh
  · intro w hw
    cases h : R ([true], w)
    · rfl
    · have hh := (hspec [true]).2 ⟨w, hw, h⟩
      have hnone : bitDecode (α := PointSetEmbeddabilityInstance) [true] = none := rfl
      simp only [pointSetEmbeddabilityDec, hnone, Bool.false_eq_true] at hh

end CSLibExtTest.Complexity.NPComplete.PointSetEmbeddabilityMemNP
