/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystemMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for MAXIMUM SATISFYING LINEAR SUBSYSTEM in NP

Checks that the NP verifier accepts fractional, negative, zero-variable, repeated-equation, and
noncanonical-encoding yes-instances and rejects inconsistent, empty, malformed, and undecodable
inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumSatisfyingLinearSubsystemMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem

example : maximumSatisfyingLinearSubsystemDec ∈ Cslib.Complexity.NP :=
  maximumSatisfyingLinearSubsystem_mem_NP

private abbrev zPos (a : ℕ) : ℕ × ℕ := (a, 0)
private abbrev zNeg (a : ℕ) : ℕ × ℕ := (0, a)

-- `2 x = -1` and `2 x = 1` with `K = 1`: satisfied by the non-integer rational `x = -1/2`.
private abbrev fracInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([zPos 2], zNeg 1), ([zPos 2], zPos 1)], 1)

-- Zero variables, two equations `0 = 0` and `0 = 1`, with `K = 1`.
private abbrev zeroVarInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (0, [([], zPos 0), ([], zPos 1)], 1)

-- Repeated equation `x = 1` counted twice with `K = 2`.
private abbrev repeatedInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([zPos 1], zPos 1), ([zPos 1], zPos 1)], 2)

-- Noncanonical encoding of `repeatedInst` (`[false]` decodes as `2` for `K`).
private def noncanonRepeated : List Bool :=
  delimit (bitEncode (1 : ℕ)) ++
    delimit (bitEncode ([([zPos 1], zPos 1), ([zPos 1], zPos 1)] :
      List (List (ℕ × ℕ) × (ℕ × ℕ)))) ++ [false]

private theorem noncanonRepeated_decode :
    bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) noncanonRepeated =
      some repeatedInst := rfl

-- Inconsistent pair `2 x = -1` and `2 x = 1` with `K = 2`.
private abbrev inconsistentInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([zPos 2], zNeg 1), ([zPos 2], zPos 1)], 2)

-- Empty equation list with `K = 1`.
private abbrev emptyInst : MinimumWeightSolutionToLinearEquationsInstance := (1, [], 1)

-- Malformed: `K = 0`.
private abbrev zeroKInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([zPos 1], zPos 1)], 0)

-- Malformed: row length `2` when `n = 1`.
private abbrev badRowInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([zPos 1, zPos 3], zPos 1)], 1)

private theorem repeatedInst_feasible :
    MaximumSatisfyingLinearSubsystemFeasible repeatedInst := by
  refine ⟨fun _ => 1, ?_⟩
  simp only [repeatedInst, List.countP_cons, List.countP_nil, intOf, zPos]
  simp only [Fin.sum_univ_one, Fin.val_zero, List.getD_cons_zero]
  norm_num

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x ∈ [bitEncode fracInst, bitEncode zeroVarInst, bitEncode repeatedInst, noncanonRepeated],
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ x ∈ [bitEncode inconsistentInst, bitEncode emptyInst, bitEncode zeroKInst,
        bitEncode badRowInst, [true]],
      ¬∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) := by
  classical
  obtain ⟨p, R, hR, hiff⟩ := maximumSatisfyingLinearSubsystem_mem_NP
  refine ⟨p, R, hR, fun x hx => (hiff x).mp ?_, fun x hx hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp only [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
      refine ⟨by unfold WellFormed fracInst; decide, ⟨fun _ => (-1 : ℚ) / 2, ?_⟩⟩
      simp only [fracInst, List.countP_cons, List.countP_nil, intOf, zPos, zNeg]
      simp only [Fin.sum_univ_one, Fin.val_zero, List.getD_cons_zero]
      norm_num
    · simp only [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
      refine ⟨by unfold WellFormed zeroVarInst; decide, ⟨Fin.elim0, ?_⟩⟩
      simp [zeroVarInst, intOf]
    · simp only [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact ⟨by unfold WellFormed repeatedInst; decide, repeatedInst_feasible⟩
    · simp only [maximumSatisfyingLinearSubsystemDec, noncanonRepeated_decode, decide_eq_true_eq]
      exact ⟨by unfold WellFormed repeatedInst; decide, repeatedInst_feasible⟩
  · have hdec := (hiff x).mpr hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp only [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode,
        decide_eq_true_eq] at hdec
      obtain ⟨_, xsol, hcnt⟩ := hdec
      simp only [inconsistentInst, List.countP_cons, List.countP_nil, intOf, zPos, zNeg] at hcnt
      simp only [Fin.sum_univ_one, Fin.val_zero, List.getD_cons_zero] at hcnt
      split_ifs at hcnt with h1 h2
      · norm_num at h1 h2
        linarith
      · omega
      · omega
      · omega
    · simp only [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode,
        decide_eq_true_eq] at hdec
      obtain ⟨_, _, hcnt⟩ := hdec
      simp [emptyInst] at hcnt
    · simp only [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode,
        decide_eq_true_eq] at hdec
      exact absurd hdec.1 (by unfold WellFormed zeroKInst; decide)
    · simp only [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode,
        decide_eq_true_eq] at hdec
      exact absurd hdec.1 (by unfold WellFormed badRowInst; decide)
    · have hnone : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none :=
        rfl
      simp [maximumSatisfyingLinearSubsystemDec, hnone] at hdec

end CSLibExtTest.Complexity.NPComplete.MaximumSatisfyingLinearSubsystemMemNP
