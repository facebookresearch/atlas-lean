/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingTwoDedicatedProcessorPrecedenceSchedulingMemNP

/-!
# Tests for NP membership of scheduling on two dedicated processors
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling (Task taskLength Prec)

-- A single verifier works on every representation of each instance and rejects decoding failures.
example : ∃ (p : Polynomial ℕ) (r : List Bool × List Bool → Bool), IsPolyTime r ∧
    (∀ (x : List Bool) (i : DedicatedProcessorsInstance), bitDecode x = some i →
      (WellFormed i ∧ DedicatedProcessorsFeasible i ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ r (x, w))) ∧
    ∀ x : List Bool, bitDecode (α := DedicatedProcessorsInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → r (x, w) = false := by
  obtain ⟨p, r, hr, h⟩ := twoDedicatedProcessorPrecedenceScheduling_mem_NP
  refine ⟨p, r, hr, ?_, ?_⟩
  · intro x i hx
    simpa [twoDedicatedProcessorPrecedenceSchedulingDec, hx] using h x
  · intro x hx w hw
    apply Bool.eq_false_iff.mpr
    intro ha
    have := (h x).mpr ⟨w, hw, ha⟩
    simp [twoDedicatedProcessorPrecedenceSchedulingDec, hx] at this

-- A precedence edge rules out finishing two unit tasks in one slot even on distinct processors.
private abbrev tight : DedicatedProcessorsInstance := (([1, 1], 2, [(0, 1)], 1), [0, 1])

example : ∃ (p : Polynomial ℕ) (r : List Bool × List Bool → Bool), IsPolyTime r ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode tight).length →
      r (bitEncode tight, w) = false := by
  obtain ⟨p, r, hr, h⟩ := twoDedicatedProcessorPrecedenceScheduling_mem_NP
  refine ⟨p, r, hr, fun w hw => Bool.eq_false_iff.mpr fun ha => ?_⟩
  have hy := (h (bitEncode tight)).mpr ⟨w, hw, ha⟩
  simp only [twoDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode,
    decide_eq_true_eq] at hy
  obtain ⟨σ, _, ht, he, _⟩ := hy.2
  have h₁ := ht ⟨1, by decide⟩
  have h₂ := he ⟨0, by decide⟩ ⟨1, by decide⟩ (by unfold Prec; decide)
  change σ ⟨1, by decide⟩ + 1 ≤ 1 at h₁
  change σ ⟨0, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ at h₂
  omega

-- With deadline `2` the chain `0 < 1` on one processor fits, so a short certificate is accepted.
private abbrev loose : DedicatedProcessorsInstance := (([1, 1], 2, [(0, 1)], 2), [0, 0])

example : ∃ (p : Polynomial ℕ) (r : List Bool × List Bool → Bool), IsPolyTime r ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode loose).length ∧
      r (bitEncode loose, w) = true := by
  obtain ⟨p, r, hr, h⟩ := twoDedicatedProcessorPrecedenceScheduling_mem_NP
  refine ⟨p, r, hr, (h (bitEncode loose)).mp ?_⟩
  simp only [twoDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  have ho : IsStrictOrder (Task loose.1) (Prec loose.1) :=
    { irrefl := by unfold Prec; decide
      trans := by unfold Prec; decide }
  refine ⟨⟨⟨⟨by decide, by decide, by decide, ho, by decide⟩, rfl, by decide⟩, rfl⟩, ?_⟩
  exact ⟨fun t => t.val, fun _ => (Finset.card_le_univ _).trans (by simp [loose]),
    by unfold taskLength; decide, by unfold Prec taskLength; decide,
    by unfold processor taskLength; decide⟩

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling
