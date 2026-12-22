/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for multiple sequence alignment with SP-score

The empty family needs no columns. For two different one-letter strings the minimum cost is
one, even allowing gaps. The verifier obtained from NP membership must accept some short
certificate at that budget and none at zero or on an undecodable input.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreMemNP

open Cslib.Algorithms.Lean MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

example : multipleSequenceAlignmentSPScoreDec
    (bitEncode (([], 0) : MultipleSequenceAlignmentSPScoreInstance)) = true := by
  classical
  simp only [multipleSequenceAlignmentSPScoreDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨trivial, [], ⟨by simp, fun i => Fin.elim0 i⟩, by decide⟩

private def input (K : ℕ) := bitEncode (([[false], [true]], K) :
  MultipleSequenceAlignmentSPScoreInstance)

private theorem accepted : multipleSequenceAlignmentSPScoreDec (input 1) = true := by
  classical
  simp only [input, multipleSequenceAlignmentSPScoreDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨trivial, [fun i => some (decide (i.val = 1))], ⟨?_, ?_⟩, ?_⟩
  · simp
  · intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  · decide

private theorem zero_implies_equal (A : MSAlignment 2 Bool) (h : msaScore unitScore 1 A ≤ 0) :
    A.map (fun c => c 0) = A.map (fun c => c 1) := by
  have hp : pairFinset 2 = {(0, 1)} := by decide
  have he : ∀ a b : Option Bool,
      columnScore unitScore 1 (a, b) = if a = b then 0 else 1 := by decide
  have hn (B : MSAlignment 2 Bool) : 0 ≤ msaScore unitScore 1 B := by
    induction B with
    | nil => exact le_rfl
    | cons c B ih =>
      change 0 ≤ columnSP unitScore 1 c + msaScore unitScore 1 B
      exact add_nonneg (by simp [columnSP, hp, he]; split <;> decide) ih
  induction A with
  | nil => rfl
  | cons c A ih =>
    change columnSP unitScore 1 c + msaScore unitScore 1 A ≤ 0 at h
    rw [columnSP, hp, Finset.sum_singleton, he] at h
    have := hn A
    by_cases hc : c 0 = c 1
    · rw [ite_eq_left hc] at h
      rw [List.map_cons, List.map_cons, hc, ih (by omega)]
    · rw [ite_eq_right hc] at h
      omega

private theorem rejected : multipleSequenceAlignmentSPScoreDec (input 0) = false := by
  classical
  simp only [input, multipleSequenceAlignmentSPScoreDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, A, ha, hb⟩
  have h := congrArg (List.filterMap id) (zero_implies_equal A (by simpa using hb))
  have he : [false] = [true] := (ha.2 0).symm.trans (h.trans (ha.2 1))
  contradiction

-- A gap between two identical letters costs two. The raw budget `[false]` also decodes to two.
example : multipleSequenceAlignmentSPScoreDec
    (delimit (bitEncode [[true], [], [true]]) ++ [false]) = true := by
  classical
  have hd : bitDecode (delimit (bitEncode [[true], [], [true]]) ++ [false]) =
      some (([[true], [], [true]], 2) : MultipleSequenceAlignmentSPScoreInstance) := by decide
  simp only [multipleSequenceAlignmentSPScoreDec, hd, decide_eq_true_eq]
  refine ⟨trivial, [fun i => if i.val = 1 then none else some true], ⟨?_, ?_⟩, ?_⟩
  · simp only [List.forall_mem_singleton]
    exact ⟨0, by decide⟩
  · intro i
    change Fin 3 at i
    fin_cases i <;> rfl
  · decide

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (input 1).length ∧ V (input 1, w) = true) ∧
    (∀ x ∈ [input 0, []], ∀ w, w.length ≤ p.eval x.length → V (x, w) = false) := by
  obtain ⟨p, V, hv, h⟩ := multipleSequenceAlignmentSPScore_mem_NP
  refine ⟨p, V, hv, (h _).mp accepted, fun x hx w hw => ?_⟩
  have hn : multipleSequenceAlignmentSPScoreDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact rejected
    · rfl
  by_contra! ha
  have := (h x).mpr ⟨w, hw, by simpa using ha⟩
  simp [hn] at this

end CSLibExtTest.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreMemNP
