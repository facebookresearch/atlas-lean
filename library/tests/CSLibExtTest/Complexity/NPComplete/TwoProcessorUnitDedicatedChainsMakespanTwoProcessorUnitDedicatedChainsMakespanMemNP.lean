/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanTwoProcessorUnitDedicatedChainsMakespanMemNP
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan

open BitstringEncoding

private def twoPredecessors : TwoProcessorUnitDedicatedChainsInstance :=
  ((2, [[0], [1], [0, 1]], 2), [(0, 2), (1, 2)])

-- Two parallel jobs followed by a job requiring both processors.
private def parallelJobs : TwoProcessorUnitDedicatedChainsInstance :=
  ((2, [[0], [1], [0, 1]], 2), [(0, 2)])

private theorem accepts : twoProcessorUnitDedicatedChainsMakespanDec (bitEncode parallelJobs) := by
  classical
  simp only [twoProcessorUnitDedicatedChainsMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  have harc {a b : ℕ} (h : (a, b) ∈ parallelJobs.2) : a < b := by
    simp [parallelJobs] at h
    omega
  have hstep {a b : ℕ} (h : Relation.TransGen (fun i j => (i, j) ∈ parallelJobs.2) a b) :
      a < b := by
    induction h with
    | single h => exact harc h
    | tail _ h ih => exact ih.trans (harc h)
  refine ⟨⟨⟨by decide, ?_, by decide⟩, rfl, by decide, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [parallelJobs]
  · simp [parallelJobs]
  · simp [parallelJobs]
  · simp [parallelJobs]
  · exact fun i h => (Nat.lt_irrefl i) (hstep h)
  · let s : Fin 3 → ℕ := fun j => if j.val = 2 then 1 else 0
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · intro j k hjk hk
      fin_cases j <;> fin_cases k <;> simp_all [parallelJobs, s]
    · intro j k
      fin_cases j <;> fin_cases k <;> simp [parallelJobs, s]
    · intro j
      fin_cases j <;> decide

private theorem rejectsFork :
    twoProcessorUnitDedicatedChainsMakespanDec (bitEncode twoPredecessors) = false := by
  classical
  simp only [twoProcessorUnitDedicatedChainsMakespanDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have h := hw.2.2.2.2.2.1 (0, 2) (by decide) (1, 2) (by decide) rfl
  cases h

private def shortBound : TwoProcessorUnitDedicatedChainsInstance :=
  ((parallelJobs.1.1, parallelJobs.1.2.1, 1), parallelJobs.2)

private theorem rejectsShortBound :
    twoProcessorUnitDedicatedChainsMakespanDec (bitEncode shortBound) = false := by
  classical
  simp only [twoProcessorUnitDedicatedChainsMakespanDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, s, hs, hb⟩
  have hedge : (0, 2) ∈ shortBound.2 := by decide
  have h : s (0 : Fin 3) + 1 ≤ s (2 : Fin 3) := hs.2 (0 : Fin 3) (2 : Fin 3) hedge
  have h' : s (2 : Fin 3) + 1 ≤ 1 := hb (2 : Fin 3)
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode parallelJobs).length ∧ R (bitEncode parallelJobs, w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode twoPredecessors).length →
        R (bitEncode twoPredecessors, w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode shortBound).length →
        R (bitEncode shortBound, w) = false) ∧
      (∀ w, w.length ≤ p.eval 0 → R ([], w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := twoProcessorUnitDedicatedChainsMakespan_mem_NP
  have reject {x : List Bool} (hx : twoProcessorUnitDedicatedChainsMakespanDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have ha := (hR x).mpr ⟨w, hw, h⟩
    simp [hx] at ha
  exact ⟨p, R, hp, (hR _).mp accepts, reject rejectsFork, reject rejectsShortBound,
    reject (x := []) rfl⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan
