/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanMultipurposeParallelMachinesInTreeReleaseMakespanMemNP

/-!
# Certificates for multipurpose parallel machine scheduling

The positive example uses a release date, a precedence edge, and two jobs on the same machine.
The rejection examples cover invalid framing, empty eligibility, and a deadline that the release
date and precedence edge make impossible.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

open BitstringEncoding
open PrecedenceConstrainedScheduling (Task taskLength Prec)
open ParallelMachinesInTreeReleaseMakespan (releaseDate)

private def jobs (K : ℕ) : MultipurposeParallelMachinesInTreeReleaseMakespanInstance :=
  ((([1, 1], 2, [(0, 1)], K), [1, 0]), [[0], [0, 1]])

private def job₀ : Task (jobs 2).1.1 := ⟨0, by decide⟩

private def job₁ : Task (jobs 2).1.1 := ⟨1, by decide⟩

private theorem wellFormed_jobs : WellFormed (jobs 3) := by
  refine ⟨⟨⟨by decide, by decide, by decide, ?_, by decide⟩, rfl, ?_⟩, rfl, by decide⟩
  · refine { irrefl := ?_, trans := ?_ }
    · unfold Prec
      decide
    · unfold Prec
      decide
  · unfold PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor Prec
    decide

private theorem feasible_jobs : MultipurposeParallelMachinesInTreeReleaseMakespanFeasible
    (jobs 3) := by
  refine ⟨fun t => t.val + 1, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold eligible
    decide
  · unfold taskLength
    decide
  · unfold releaseDate
    decide
  · unfold Prec taskLength
    decide
  · unfold taskLength
    decide

private theorem rejects_tight_deadline :
    ¬ MultipurposeParallelMachinesInTreeReleaseMakespanFeasible (jobs 2) := by
  rintro ⟨σ, _, _, _, hr, hp, hK⟩
  have h₀ := hr job₀
  have h₁ := hp job₀ job₁ (by unfold Prec; decide)
  have h₂ := hK job₁
  have e₀ : releaseDate (jobs 2).1 job₀ = 1 := by decide
  have e₁ : taskLength (jobs 2).1.1 job₀ = 1 := by decide
  have e₂ : taskLength (jobs 2).1.1 job₁ = 1 := by decide
  have e₃ : (jobs 2).1.1.2.2.2 = 2 := rfl
  omega

private def emptyEligibility : MultipurposeParallelMachinesInTreeReleaseMakespanInstance :=
  ((jobs 3).1, [[], [0, 1]])

private theorem rejects_empty_eligibility : ¬ WellFormed emptyEligibility := by
  intro h
  exact (h.2.2 [] (by decide)).1 rfl

example :
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool), Cslib.Complexity.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode (jobs 3)).length ∧ R (bitEncode (jobs 3), w)) ∧
      (¬ ∃ w, w.length ≤ p.eval (bitEncode (jobs 2)).length ∧ R (bitEncode (jobs 2), w)) ∧
      (¬ ∃ w, w.length ≤ p.eval (bitEncode emptyEligibility).length ∧
        R (bitEncode emptyEligibility, w)) ∧
      (¬ ∃ w, w.length ≤ p.eval [true].length ∧ R ([true], w)) := by
  obtain ⟨p, R, hR, h⟩ := multipurposeParallelMachinesInTreeReleaseMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, (h _).not.mp ?_, (h _).not.mp ?_, (h _).not.mp ?_⟩
  · simpa [multipurposeParallelMachinesInTreeReleaseMakespanDec] using
      And.intro wellFormed_jobs feasible_jobs
  · simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, rejects_tight_deadline]
  · simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, rejects_empty_eligibility]
  · have hu : bitDecode (α := MultipurposeParallelMachinesInTreeReleaseMakespanInstance)
        [true] = none := rfl
    simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, hu]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan
