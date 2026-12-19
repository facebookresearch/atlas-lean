/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionPrecedenceConstrainedSchedulingTotalCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running WellFormed)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion

/-- At most one of two unit tasks runs at any time when they start at `0` and `1`. -/
private theorem staggered (u : ℕ) :
    (running ([1, 1], 1, [(0, 1)], 3) ![0, 1] u).card ≤ 1 := by
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- The chain `0 < 1` on one machine is well formed for every bound `K > 0`. -/
private theorem chain_wf (K : ℕ) (hK : 0 < K) : WellFormed ([1, 1], 1, [(0, 1)], K) := by
  refine ⟨by simp, Nat.one_pos, by simp, ?_, hK⟩
  exact
    { irrefl := fun t ht => by
        change ((t : ℕ), (t : ℕ)) ∈ [(0, 1)] at ht
        simp at ht
        omega
      trans := fun a b c hab hbc => by
        change ((a : ℕ), (b : ℕ)) ∈ [(0, 1)] at hab
        change ((b : ℕ), (c : ℕ)) ∈ [(0, 1)] at hbc
        simp at hab hbc
        omega }

/-- The chain runs at times `0` and `1`, total completion time `3`: a yes-instance. -/
private theorem chain_yes :
    precedenceConstrainedSchedulingTotalCompletionDec
      (bitEncode (([1, 1], 1, [(0, 1)], 3) : PrecedenceConstrainedSchedulingInstance)) = true := by
  classical
  have hf : PrecedenceConstrainedSchedulingTotalCompletionFeasible ([1, 1], 1, [(0, 1)], 3) :=
    ⟨![0, 1], staggered, by unfold Prec taskLength; decide, by decide⟩
  simp [precedenceConstrainedSchedulingTotalCompletionDec, chain_wf 3 (by decide), hf]

/-- Task `0` completes at `1` at the earliest and task `1` at `2`, so the bound `2` fails. -/
private theorem chain_no :
    precedenceConstrainedSchedulingTotalCompletionDec
      (bitEncode (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  have hf : ¬ PrecedenceConstrainedSchedulingTotalCompletionFeasible ([1, 1], 1, [(0, 1)], 2) := by
    rintro ⟨σ, -, hP, hc⟩
    have h := hP 0 1 (by simp [Prec])
    change ∑ t : Fin 2, (σ t + taskLength ([1, 1], 1, [(0, 1)], 2) t) ≤ 2 at hc
    simp [Fin.sum_univ_two, taskLength] at h hc
    omega
  simp [precedenceConstrainedSchedulingTotalCompletionDec, hf]

/-- The theorem gives a polynomial-time verifier: the yes-instance has a short accepted
certificate, while every short certificate for the no-instance is rejected. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode (([1, 1], 1, [(0, 1)], 3) : PrecedenceConstrainedSchedulingInstance)).length ∧
      R (bitEncode (([1, 1], 1, [(0, 1)], 3) : PrecedenceConstrainedSchedulingInstance), w) =
        true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance)).length →
      R (bitEncode (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance), w) =
        false) := by
  obtain ⟨p, R, hR, h⟩ := precedenceConstrainedSchedulingTotalCompletion_mem_NP
  refine ⟨p, R, hR, (h _).mp chain_yes, fun w hw => ?_⟩
  cases hr : R (bitEncode (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance),
    w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [chain_no] at ha
    contradiction

/-- A truncated encoding is rejected by the verifier with every short certificate. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval [true].length → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := precedenceConstrainedSchedulingTotalCompletion_mem_NP
  have hd : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  have hno : precedenceConstrainedSchedulingTotalCompletionDec [true] = false := by
    simp [precedenceConstrainedSchedulingTotalCompletionDec, hd]
  refine ⟨p, R, hR, fun w hw => ?_⟩
  cases hr : R ([true], w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [hno] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionMemNP
