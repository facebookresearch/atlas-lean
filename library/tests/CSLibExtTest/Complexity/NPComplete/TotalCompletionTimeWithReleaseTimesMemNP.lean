/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES NP membership tests

The tests check:
* the decision problem accepts the two-task yes-instance `([(1, 0), (1, 1)], 3)`, the empty-task
  instance `([], 1)`, and the noncanonical bit string `[false, false]` decoding to `([], 2)`;
* the decision problem rejects the two-task no-instance `([(1, 0), (1, 1)], 2)`, the zero-bound
  malformed instance `([], 0)`, the zero-length malformed instance `([(0, 0)], 1)`, and the
  undecodable bit string `[true]`;
* the polynomial-time verifier given by `totalCompletionTimeWithReleaseTimes_mem_NP` accepts some
  polynomially bounded certificate on the yes-instance, the empty-task instance, and
  `[false, false]`, and rejects every polynomially bounded certificate on the no-instance, the
  zero-bound instance, the zero-length instance, and `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
  (IsOneProcessorSchedule)

-- Tasks `(1, 0)` and `(1, 1)` (length, release time), bound `3`.
private abbrev yesInst : TotalCompletionTimeWithReleaseTimesInstance := ([(1, 0), (1, 1)], 3)

-- The same tasks with bound `2`.
private abbrev noInst : TotalCompletionTimeWithReleaseTimesInstance := ([(1, 0), (1, 1)], 2)

-- Empty task list with positive bound `1`.
private abbrev emptyYesInst : TotalCompletionTimeWithReleaseTimesInstance := ([], 1)

-- Empty task list with zero bound `0` (malformed).
private abbrev zeroBoundInst : TotalCompletionTimeWithReleaseTimesInstance := ([], 0)

-- Single task of length `0` with bound `1` (malformed).
private abbrev zeroLenInst : TotalCompletionTimeWithReleaseTimesInstance := ([(0, 0)], 1)

private theorem yesInst_accepted :
    totalCompletionTimeWithReleaseTimesDec (bitEncode yesInst) = true := by
  have hw : WellFormed yesInst := by unfold WellFormed; decide
  have hf : TotalCompletionTimeWithReleaseTimesFeasible yesInst :=
    ⟨fun t => t.val, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw, hf]

private theorem emptyYesInst_accepted :
    totalCompletionTimeWithReleaseTimesDec (bitEncode emptyYesInst) = true := by
  have hw : WellFormed emptyYesInst := by unfold WellFormed; decide
  have hf : TotalCompletionTimeWithReleaseTimesFeasible emptyYesInst :=
    ⟨fun t => t.elim0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw, hf]

private theorem noncanonical_accepted :
    totalCompletionTimeWithReleaseTimesDec [false, false] = true := by
  have hd : bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) [false, false] =
      some ([], 2) := rfl
  have hw : WellFormed (([], 2) : TotalCompletionTimeWithReleaseTimesInstance) := by
    unfold WellFormed; decide
  have hf : TotalCompletionTimeWithReleaseTimesFeasible
      (([], 2) : TotalCompletionTimeWithReleaseTimesInstance) :=
    ⟨fun t => t.elim0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩
  simp [totalCompletionTimeWithReleaseTimesDec, hd, hw, hf]

private theorem noInst_rejected :
    totalCompletionTimeWithReleaseTimesDec (bitEncode noInst) = false := by
  have hinf : ¬ TotalCompletionTimeWithReleaseTimesFeasible noInst := by
    rintro ⟨σ, -, hrel, hsum⟩
    have h1 := hrel 1
    have e : taskLength noInst 0 = 1 ∧ taskLength noInst 1 = 1 ∧ releaseTime noInst 1 = 1 := by
      decide
    change ∑ t : Fin 2, (σ t + taskLength noInst t) ≤ 2 at hsum
    simp only [Fin.sum_univ_two] at hsum
    rw [e.1, e.2.1] at hsum
    rw [e.2.2] at h1
    omega
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hinf]

private theorem zeroBoundInst_rejected :
    totalCompletionTimeWithReleaseTimesDec (bitEncode zeroBoundInst) = false := by
  have hw : ¬ WellFormed zeroBoundInst := by unfold WellFormed; decide
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw]

private theorem zeroLenInst_rejected :
    totalCompletionTimeWithReleaseTimesDec (bitEncode zeroLenInst) = false := by
  have hw : ¬ WellFormed zeroLenInst := by unfold WellFormed; decide
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw]

private theorem undecodable_rejected :
    totalCompletionTimeWithReleaseTimesDec [true] = false := by
  have hd : bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) [true] = none := rfl
  simp [totalCompletionTimeWithReleaseTimesDec, hd]

example : totalCompletionTimeWithReleaseTimesDec (bitEncode yesInst) = true := yesInst_accepted

example : totalCompletionTimeWithReleaseTimesDec (bitEncode emptyYesInst) = true :=
  emptyYesInst_accepted

example : totalCompletionTimeWithReleaseTimesDec [false, false] = true := noncanonical_accepted

example : totalCompletionTimeWithReleaseTimesDec (bitEncode noInst) = false := noInst_rejected

example : totalCompletionTimeWithReleaseTimesDec (bitEncode zeroBoundInst) = false :=
  zeroBoundInst_rejected

example : totalCompletionTimeWithReleaseTimesDec (bitEncode zeroLenInst) = false :=
  zeroLenInst_rejected

example : totalCompletionTimeWithReleaseTimesDec [true] = false := undecodable_rejected

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInst).length ∧
      R (bitEncode yesInst, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyYesInst).length ∧
      R (bitEncode emptyYesInst, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval [false, false].length ∧
      R ([false, false], w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode noInst).length →
      R (bitEncode noInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode zeroBoundInst).length →
      R (bitEncode zeroBoundInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode zeroLenInst).length →
      R (bitEncode zeroLenInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval [true].length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := totalCompletionTimeWithReleaseTimes_mem_NP
  have rej : ∀ x, totalCompletionTimeWithReleaseTimesDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
        have ha := (h x).mpr ⟨w, hw, hr⟩
        rw [hx] at ha
        contradiction
  exact ⟨p, R, hR, (h _).mp yesInst_accepted, (h _).mp emptyYesInst_accepted,
    (h _).mp noncanonical_accepted, rej _ noInst_rejected, rej _ zeroBoundInst_rejected,
    rej _ zeroLenInst_rejected, rej _ undecodable_rejected⟩

end CSLibExtTest.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesMemNP
