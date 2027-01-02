/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognitionSatDecPolyManyOneRedUnitTwoIntervalGraphRecognition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the reduction from SAT to unit 2-interval graph recognition

Check graph decoding, a concrete representation and both decisions of the reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace UnitTwoIntervalGraphRecognitionSatDecPolyManyOneRedUnitTwoIntervalGraphRecognition

open MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition
open MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK
  (IntervalNumberAtMostKInstance Graph WellFormed)
open MetaMathlibExt.BitstringEncoding

example : unitTwoIntervalGraphRecognitionDec [] = false := by
  rfl

example : unitTwoIntervalGraphRecognitionDec
    (bitEncode ((3, [(0, 1), (1, 0)]) : IntervalNumberAtMostKInstance)) = false := by
  classical
  have h : ¬ WellFormed
      ((3, [(0, 1), (1, 0)]) : IntervalNumberAtMostKInstance) := by
    intro h
    exact (h.2 (0, 1) (by simp)).2.2.2 (by simp)
  simp [unitTwoIntervalGraphRecognitionDec, h]

private def triangle : IntervalNumberAtMostKInstance := (3, [(0, 1), (0, 2), (1, 2)])

example : unitTwoIntervalGraphRecognitionDec (bitEncode triangle) = true := by
  classical
  simp only [unitTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · norm_num [triangle, WellFormed]
  · change IsUnitTwoIntervalGraph (Graph triangle)
    refine ⟨fun _ j => if j = 0 then (0 : ℝ) else 3, ?_, ?_⟩
    · intro v
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨x, hx⟩
      have h₁ : x ≤ (1 : ℝ) := by simpa using hx.1.2
      have h₂ : (3 : ℝ) ≤ x := by simpa using hx.2.1
      exact (by norm_num : ¬ ((3 : ℝ) ≤ 1)) (h₂.trans h₁)
    · intro u v ne
      constructor
      · intro _
        refine ⟨0, Set.mem_iUnion.mpr ⟨0, ?_⟩, Set.mem_iUnion.mpr ⟨0, ?_⟩⟩ <;> norm_num
      · intro _
        refine ⟨ne, ?_⟩
        fin_cases u <;> fin_cases v <;>
          first
          | exact (ne rfl).elim
          | decide

open Cslib.CookLevin (encodeCNF encodeCNF_injective satDec CNFSat)

private def satisfiable : List (List (ℕ × Bool)) := [[(0, true), (2, true)], [(0, false)]]

private def unsatisfiable : List (List (ℕ × Bool)) := [[(2, true)], [(2, false)]]

example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      unitTwoIntervalGraphRecognitionDec (f (encodeCNF satisfiable)) = true ∧
      unitTwoIntervalGraphRecognitionDec (f (encodeCNF unsatisfiable)) = false := by
  classical
  obtain ⟨f, htime, hcorrect⟩ := satDec_polyManyOneRed_unitTwoIntervalGraphRecognition
  refine ⟨f, htime, ?_, ?_⟩
  · rw [← hcorrect]
    unfold satDec
    apply ite_eq_left
    change ∃ φ, encodeCNF φ = encodeCNF satisfiable ∧ CNFSat φ
    refine ⟨satisfiable, rfl, fun v => decide (v = 2), ?_⟩
    intro c hc
    simp [satisfiable] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by simp, by decide⟩
    · exact ⟨0, false, by simp, by decide⟩
  · rw [← hcorrect]
    unfold satDec
    apply ite_eq_right
    rintro ⟨φ, hφ, a, ha⟩
    have h := encodeCNF_injective hφ
    subst φ
    have ht := ha [(2, true)] (by simp [unsatisfiable])
    have hf := ha [(2, false)] (by simp [unsatisfiable])
    obtain ⟨u, b, hmem, hab⟩ := ht
    obtain ⟨v, d, hmem', had⟩ := hf
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem hmem'
    obtain ⟨rfl, rfl⟩ := hmem
    obtain ⟨rfl, rfl⟩ := hmem'
    exact Bool.noConfusion (hab.symm.trans had)

end UnitTwoIntervalGraphRecognitionSatDecPolyManyOneRedUnitTwoIntervalGraphRecognition
end CSLibExtTest.Complexity.NPComplete
