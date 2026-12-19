/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTimeUnitDedicatedProcessorCompletionTimeMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Certificates for two jobs sharing a processor

The same verifier must accept a bounded witness at budget three and reject every
bounded witness at budget two, on malformed input and on a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitDedicatedProcessorCompletionTimeUnitDedicatedProcessorCompletionTimeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
open MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime

private def jobs (k : ℕ) : UnitDedicatedProcessorInstance := (2, [[0, 1], [1]], k)

private theorem accepted : unitDedicatedProcessorCompletionTimeDec (bitEncode (jobs 3)) = true := by
  simp only [unitDedicatedProcessorCompletionTimeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, jobs], fun j => j.val, ?_, ?_⟩
  · change ∑ j : Fin 2, (j.val + 1) ≤ 3
    rw [Fin.sum_univ_two]
    decide
  · intro j j' hne _
    have h : j.val ≠ j'.val := fun e => hne (Fin.ext e)
    dsimp only
    omega

private theorem rejected : unitDedicatedProcessorCompletionTimeDec (bitEncode (jobs 2)) = false := by
  simp only [unitDedicatedProcessorCompletionTimeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, s, hb, hc⟩
  change Fin 2 → ℕ at s
  change ∑ j : Fin 2, (s j + 1) ≤ 2 at hb
  rw [Fin.sum_univ_two] at hb
  have h := hc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp) ⟨1, by simp [jobs], by simp [jobs]⟩
  change s 0 + 1 ≤ s 1 ∨ s 1 + 1 ≤ s 0 at h
  omega

private def malformed : UnitDedicatedProcessorInstance := (2, [[0, 0], [1]], 3)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (jobs 3)).length ∧
      R (bitEncode (jobs 3), w)) ∧
    ∀ x ∈ [bitEncode (jobs 2), bitEncode malformed, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, h⟩ := unitDedicatedProcessorCompletionTime_mem_NP
  refine ⟨p, R, hp, (h _).mp accepted, ?_⟩
  intro x hx w hw
  have hn : unitDedicatedProcessorCompletionTimeDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact rejected
    · simp [unitDedicatedProcessorCompletionTimeDec, malformed, WellFormed]
    · rfl
  exact Bool.eq_false_iff.mpr fun hr => Bool.noConfusion (hn.symm.trans ((h x).mpr ⟨w, hw, hr⟩))

end CSLibExtTest.Complexity.NPComplete.UnitDedicatedProcessorCompletionTimeUnitDedicatedProcessorCompletionTimeMemNP
