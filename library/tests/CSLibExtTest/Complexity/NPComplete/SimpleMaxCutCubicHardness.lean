/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import all CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicHardness

/-!
# Tests for the reduction from SAT to SIMPLE MAX CUT on cubic graphs

The map to cubic graphs is evaluated on one edge between vertices with large numbers and on
inputs that it must reject, and it keeps the answer for a triangle with thresholds 2 and 3. The
public theorem gives one map that accepts a satisfiable formula and rejects an unsatisfiable
formula and a bit string that encodes no formula; with membership in NP it gives NP-completeness.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCubicHardness

open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.Complexity.NPComplete
open MaxCut (MaxCutInstance MaxCutFeasible)
open SimpleMaxCutCubic

-- One edge: its endpoints get the numbers 0 and 1, whatever their size, and twelve new edges
-- raise every degree from 1 to 3.
example : cubic (10 ^ 40, [(10 ^ 30, 3)], 1) = (12,
    [(6, 0), (7, 1), (8, 2), (9, 3), (10, 4), (11, 5),
      (0, 4), (1, 5), (2, 3), (0, 5), (1, 3), (2, 4),
      (6, 10), (7, 11), (8, 9), (6, 11), (7, 9), (8, 10)], 18) := by
  decide

-- A zero threshold and an endpoint out of range are rejected directly.
example : cubic (4, [(0, 3)], 0) = (0, [], 0) := by decide
example : cubic (3, [(0, 3)], 1) = (0, [], 0) := by decide

-- A loop, an edge listed in both directions and a vertex of degree 4 stay malformed.
example : ¬ WellFormed (cubic (2, [(1, 1)], 1)) := fun h =>
  (h.1.2 (0, 0) (by decide)).2.2.1 rfl
example : ¬ WellFormed (cubic (2, [(0, 1), (1, 0)], 1)) := fun h =>
  (h.1.2 (0, 12) (by decide)).2.2.2 (by decide)

private def star : MaxCutInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1)

example : ¬ WellFormed (cubic star) := fun h => absurd
  ((degree_eq (K := (cubic star).2.2) h.1 ⟨0, by decide⟩).symm.trans (h.2.1 _)) (by decide)

private def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

private theorem triangle_wellFormed (K : ℕ) (hK : 0 < K) :
    SimpleMaxCutDegreeThree.WellFormed (3, triangle, K) := by
  classical
  have h : ∀ e ∈ triangle, e.1 < 3 ∧ e.2 < 3 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ triangle := by decide
  refine ⟨⟨(by decide : triangle.Nodup), h⟩, fun v => ?_, hK⟩
  simpa using (SimpleGraph.degree_lt_card_verts v).le

-- Some cut of a triangle crosses two of its edges, and none crosses all three.
example : WellFormed (cubic (3, triangle, 2)) ∧ MaxCutFeasible (cubic (3, triangle, 2)) :=
  have hw := triangle_wellFormed 2 (by decide)
  (cubic_correct _).mpr ⟨hw, (feasible_iff hw.1).mpr ⟨fun v => v == 0, by decide⟩⟩

example : ¬ (WellFormed (cubic (3, triangle, 3)) ∧ MaxCutFeasible (cubic (3, triangle, 3))) := by
  rw [cubic_correct]
  rintro ⟨hw, hf⟩
  obtain ⟨a, ha⟩ := (feasible_iff hw.1).mp hf
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [cut, triangle, h₀, h₁, h₂] at ha

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    simpleMaxCutCubicDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    simpleMaxCutCubicDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    simpleMaxCutCubicDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_simpleMaxCutCubic
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h, satDec]
    exact ite_eq_right fun ⟨φ, hφ, _⟩ => by simp [encodeCNF] at hφ

example : NPComplete simpleMaxCutCubicDec :=
  NPComplete.mk simpleMaxCutCubic_mem_NP (NPHard.of_polyManyOneRed
    CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_simpleMaxCutCubic)

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCubicHardness
