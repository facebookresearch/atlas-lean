/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SerialBatchingReleaseCompletionSerialBatchingReleaseCompletionMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES belonging to NP

The membership theorem, its unfolded form, and what it gives on concrete inputs: every verifier
it provides accepts a short certificate of a yes-instance, and accepts no certificate of a
well-formed instance whose release date makes the bound too small, of an instance with setup
time `0`, a processing time `0` or bound `0`, or of an undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.SerialBatchingReleaseCompletionSerialBatchingReleaseCompletionMemNP

open MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion
open MetaMathlibExt.BitstringEncoding

/-- The membership theorem. -/
example : serialBatchingReleaseCompletionDec ∈ Cslib.Complexity.NP :=
  serialBatchingReleaseCompletion_mem_NP

/-- Unfolded: a polynomial-time verifier with polynomially bounded certificates. -/
theorem exists_verifier : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ x, serialBatchingReleaseCompletionDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  serialBatchingReleaseCompletion_mem_NP

/-- A verifier of a decision problem rejects every short certificate of a no-input. -/
theorem verifier_rejects {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
    (h : ∀ x, serialBatchingReleaseCompletionDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    {x : List Bool} (hx : serialBatchingReleaseCompletionDec x = false) (w : List Bool)
    (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
  by_contra hR
  rw [Bool.not_eq_false] at hR
  have := (h x).mpr ⟨w, hw, hR⟩
  rw [hx] at this
  exact Bool.false_ne_true this

/-! ### A yes-instance -/

/-- Setup time `1`, jobs `(p, r) = (1, 0)` and `(2, 3)`, and bound `7`: the first job alone in
batch `0` is set up at time `0` and completes at time `2`, and the second job alone in batch `1`
is set up at time `2`, starts at its release date `3` and completes at time `5`. -/
def yesInst : SerialBatchingReleaseCompletionInstance := (1, [(1, 0), (2, 3)], 7)

theorem yesInst_wellFormed : WellFormed yesInst := by
  unfold WellFormed yesInst
  decide

theorem yesInst_feasible : SerialBatchingReleaseCompletionFeasible yesInst := by
  refine ⟨fun j => j.1, fun k => 2 * k, ?_, ?_, ?_⟩
  · unfold IsBatchSchedule batchCompletion proc yesInst
    decide
  · unfold release yesInst
    decide
  · unfold completion batchCompletion proc yesInst
    decide

theorem dec_yesInst : serialBatchingReleaseCompletionDec (bitEncode yesInst) = true := by
  simp only [serialBatchingReleaseCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨yesInst_wellFormed, yesInst_feasible⟩

/-- Some verifier accepts a short certificate of the yes-instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode yesInst).length ∧ R (bitEncode yesInst, w) = true := by
  obtain ⟨p, R, hR, h⟩ := exists_verifier
  exact ⟨p, R, hR, (h _).mp dec_yesInst⟩

/-! ### A well-formed instance whose release date makes the bound too small -/

/-- Setup time `1`, one job `(p, r) = (2, 4)`, and bound `5`: the job cannot start before its
release date `4`, so it cannot complete before time `6` (without the release date it could
complete at time `3`). -/
def tightInst : SerialBatchingReleaseCompletionInstance := (1, [(2, 4)], 5)

theorem tightInst_wellFormed : WellFormed tightInst := by
  unfold WellFormed tightInst
  decide

theorem tightInst_not_feasible : ¬SerialBatchingReleaseCompletionFeasible tightInst := by
  rintro ⟨b, S, -, hrel, hsum⟩
  have j0 : (⟨0, Nat.zero_lt_one⟩ : Fin (numJobs tightInst)) ∈
      Finset.univ.filter (fun j => b j = b ⟨0, Nat.zero_lt_one⟩) := by simp
  have hbatch : proc tightInst ⟨0, Nat.zero_lt_one⟩ ≤
      ∑ j ∈ Finset.univ.filter (fun j => b j = b ⟨0, Nat.zero_lt_one⟩), proc tightInst j :=
    Finset.single_le_sum (f := proc tightInst) (fun _ _ => Nat.zero_le _) j0
  have hone : completion tightInst b S ⟨0, Nat.zero_lt_one⟩ ≤ tightInst.2.2 :=
    le_trans (Finset.single_le_sum (f := fun j => completion tightInst b S j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) hsum
  have hr := hrel ⟨0, Nat.zero_lt_one⟩
  have ep : proc tightInst ⟨0, Nat.zero_lt_one⟩ = 2 := rfl
  have er : release tightInst ⟨0, Nat.zero_lt_one⟩ = 4 := rfl
  have es : tightInst.1 = 1 := rfl
  have eK : tightInst.2.2 = 5 := rfl
  unfold completion batchCompletion at hone
  omega

theorem dec_tightInst : serialBatchingReleaseCompletionDec (bitEncode tightInst) = false := by
  simp only [serialBatchingReleaseCompletionDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  exact fun _ => tightInst_not_feasible

/-- Every verifier rejects every short certificate of the instance with too small a bound. -/
example {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
    (h : ∀ x, serialBatchingReleaseCompletionDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    (w : List Bool) (hw : w.length ≤ p.eval (bitEncode tightInst).length) :
    R (bitEncode tightInst, w) = false :=
  verifier_rejects h dec_tightInst w hw

/-! ### Malformed instances -/

/-- A malformed instance is a no-instance. -/
theorem dec_of_not_wellFormed {i : SerialBatchingReleaseCompletionInstance}
    (hi : ¬WellFormed i) : serialBatchingReleaseCompletionDec (bitEncode i) = false := by
  simp only [serialBatchingReleaseCompletionDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  exact fun hw => absurd hw hi

/-- The setup time is `0`. -/
def zeroSetupInst : SerialBatchingReleaseCompletionInstance := (0, [(1, 0)], 5)

/-- The processing time of the only job is `0`. -/
def zeroProcInst : SerialBatchingReleaseCompletionInstance := (1, [(0, 0)], 5)

/-- The bound is `0`; with no jobs, the empty schedule would meet it. -/
def zeroBoundInst : SerialBatchingReleaseCompletionInstance := (1, [], 0)

theorem zeroSetupInst_not_wellFormed : ¬WellFormed zeroSetupInst := by
  unfold WellFormed zeroSetupInst
  decide

theorem zeroProcInst_not_wellFormed : ¬WellFormed zeroProcInst := by
  unfold WellFormed zeroProcInst
  decide

theorem zeroBoundInst_not_wellFormed : ¬WellFormed zeroBoundInst := by
  unfold WellFormed zeroBoundInst
  decide

theorem zeroBoundInst_feasible : SerialBatchingReleaseCompletionFeasible zeroBoundInst :=
  ⟨fun j => j.1, id, fun j => j.elim0, fun j => j.elim0, by simp [zeroBoundInst]⟩

/-- Every verifier rejects every short certificate of each malformed instance. -/
example {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
    (h : ∀ x, serialBatchingReleaseCompletionDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) (w : List Bool) :
    (w.length ≤ p.eval (bitEncode zeroSetupInst).length →
      R (bitEncode zeroSetupInst, w) = false) ∧
    (w.length ≤ p.eval (bitEncode zeroProcInst).length →
      R (bitEncode zeroProcInst, w) = false) ∧
    (w.length ≤ p.eval (bitEncode zeroBoundInst).length →
      R (bitEncode zeroBoundInst, w) = false) :=
  ⟨verifier_rejects h (dec_of_not_wellFormed zeroSetupInst_not_wellFormed) w,
    verifier_rejects h (dec_of_not_wellFormed zeroProcInst_not_wellFormed) w,
    verifier_rejects h (dec_of_not_wellFormed zeroBoundInst_not_wellFormed) w⟩

/-! ### An undecodable bit string -/

theorem dec_undecodable : serialBatchingReleaseCompletionDec [true] = false := by
  have hd : bitDecode (α := SerialBatchingReleaseCompletionInstance) [true] = none := rfl
  simp [serialBatchingReleaseCompletionDec, hd]

/-- Every verifier rejects every short certificate of the undecodable bit string. -/
example {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
    (h : ∀ x, serialBatchingReleaseCompletionDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    (w : List Bool) (hw : w.length ≤ p.eval [true].length) : R ([true], w) = false :=
  verifier_rejects h dec_undecodable w hw

end CSLibExtTest.Complexity.NPComplete.SerialBatchingReleaseCompletionSerialBatchingReleaseCompletionMemNP
