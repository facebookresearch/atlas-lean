/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# UNSATISFYING LINEAR SUBSYSTEM NP membership tests

The tests decide instances with rational non-integer solutions, negative coefficients, zero
variables, boundary `K = m`, infeasible contradictory systems, malformed instances (`K = 0`,
`K > m`, empty equation list, wrong row length), and undecodable bit strings, and they extract the
polynomial-time verifier provided by `unsatisfyingLinearSubsystem_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnsatisfyingLinearSubsystemMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem

-- Rational non-integer solution: `2x = 1`, `2x = 1`, `3x = 1` with `K = 1` (`x = 1/2` leaves 1).
private def rationalInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([(2, 0)], (1, 0)), ([(2, 0)], (1, 0)), ([(3, 0)], (1, 0))], 1)

private theorem rationalInst_accepted :
    unsatisfyingLinearSubsystemDec (bitEncode rationalInst) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed rationalInst; decide, ?_⟩
  refine ⟨fun _ => 1 / 2, ?_⟩
  change (List.filter (fun e => decide (rowValue (n := 1) e.1 (fun _ => 1 / 2) ≠ intOf e.2))
    [([(2, 0)], (1, 0)), ([(2, 0)], (1, 0)), ([(3, 0)], (1, 0))]).length ≤ 1
  norm_num [rowValue, intOf]

-- Negative coefficients and two variables: `x - 2y = -1`, `2x + y = 3`, `x + y = 0` with `K = 1`.
private def signedInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (2, [([(1, 0), (0, 2)], (0, 1)), ([(2, 0), (1, 0)], (3, 0)), ([(1, 0), (1, 0)], (0, 0))], 1)

private theorem signedInst_accepted :
    unsatisfyingLinearSubsystemDec (bitEncode signedInst) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed signedInst; decide, ?_⟩
  refine ⟨fun _ => 1, ?_⟩
  change (List.filter (fun e => decide (rowValue (n := 2) e.1 (fun _ => 1) ≠ intOf e.2))
    [([(1, 0), (0, 2)], (0, 1)), ([(2, 0), (1, 0)], (3, 0)), ([(1, 0), (1, 0)], (0, 0))]).length ≤ 1
  norm_num [rowValue, intOf, Fin.sum_univ_two]

-- Degenerate `n = 0`: `0 = 0` and `0 = 1` with `K = 1` leaves 1 equation unsatisfied.
private def zeroVarInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (0, [([], (0, 0)), ([], (1, 0))], 1)

example : unsatisfyingLinearSubsystemDec (bitEncode zeroVarInst) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed zeroVarInst; decide, Fin.elim0, ?_⟩
  norm_num [zeroVarInst, rowValue, intOf]

-- Boundary `K = m`: every equation may be unsatisfied.
example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(0, 0)], (1, 0)), ([(0, 0)], (2, 0))], 2) :
      MinimumWeightSolutionToLinearEquationsInstance)) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun _ => 0, ?_⟩
  norm_num [rowValue, intOf]

-- Contradictory system: `x = 0`, `x = 1`, `x = 2` with `K = 1` is infeasible.
private def contraInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([(1, 0)], (0, 0)), ([(1, 0)], (1, 0)), ([(1, 0)], (2, 0))], 1)

private theorem contraInst_rejected :
    unsatisfyingLinearSubsystemDec (bitEncode contraInst) = false := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, x, h⟩
  change (List.filter (fun e => decide (rowValue (n := 1) e.1 x ≠ intOf e.2))
    [([(1, 0)], (0, 0)), ([(1, 0)], (1, 0)), ([(1, 0)], (2, 0))]).length ≤ 1 at h
  simp only [List.filter_cons, List.filter_nil, rowValue, intOf, Fin.sum_univ_one,
    Fin.val_zero, List.getD_cons_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, one_mul] at h
  by_cases h0 : x (0 : Fin 1) = 0
  · simp [h0] at h
  · by_cases h1 : x (0 : Fin 1) = 1
    · simp [h1] at h
    · by_cases h2 : x (0 : Fin 1) = 2
      · simp [h2] at h
      · simp [h0, h1, h2] at h

-- Malformed instances: `K = 0`, `K > m`, empty equation list, wrong row length.
example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(1, 0)], (1, 0))], 0) :
      MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(1, 0)], (1, 0))], 2) :
      MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [], 1) : MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(1, 0), (2, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

-- Undecodable bit strings are rejected.
example : unsatisfyingLinearSubsystemDec [true] = false := by
  have hd : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
  simp [unsatisfyingLinearSubsystemDec, hd]

example : unsatisfyingLinearSubsystemDec [] = false := by
  have hd : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [] = none := rfl
  simp [unsatisfyingLinearSubsystemDec, hd]

-- Extracting the polynomial-time verifier from `unsatisfyingLinearSubsystem_mem_NP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode rationalInst).length ∧
      R (bitEncode rationalInst, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode signedInst).length ∧
      R (bitEncode signedInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode contraInst).length →
      R (bitEncode contraInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unsatisfyingLinearSubsystem_mem_NP
  refine ⟨p, R, hR, (h _).mp rationalInst_accepted, (h _).mp signedInst_accepted,
    fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode contraInst, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [contraInst_rejected] at ha
      contradiction
  · cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      have hd : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
      simp [unsatisfyingLinearSubsystemDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.UnsatisfyingLinearSubsystemMemNP
