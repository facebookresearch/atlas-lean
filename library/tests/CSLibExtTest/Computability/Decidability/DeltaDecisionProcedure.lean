/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.DeltaDecisionProcedure
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Computability.Decidability.DeltaSMT

open Cslib.Decidability Cslib.Decidability.DeltaSMT
open MathlibExt.Analysis.Numerical.DeltaWeakening

-- No comparison, connective or term program is lost in the code.
example : Function.Injective matrixCode := by
  intro p q h
  induction p generalizing q with
  | atom c t => cases c <;> cases q with
    | atom d u => cases d <;> simp_all [matrixCode, Nat.pair_eq_pair]
    | _ => simp [matrixCode, Nat.pair_eq_pair] at h
  | conj l r il ir | disj l r il ir =>
    cases q
    case atom c t => cases c <;> simp [matrixCode, Nat.pair_eq_pair] at h
    all_goals simp [matrixCode, Nat.pair_eq_pair] at h ⊢
    exact ⟨il h.1, ir h.2⟩

-- In one dimension the oracle instruction itself computes the coordinate function.
private theorem identity_valid (box : RationalBox 1) (c : Comparison) :
    ComputesTermsOn box (fun x _ => x 0) (.atom c .oracle) := by
  intro x _ a ha k
  refine ⟨a k, ?_, by simpa using ha k 0⟩
  unfold oracleEval
  refine (Nat.rfindOpt_mono ?_).mpr ⟨k + 1, by simp [oracleEvaln.eq_def]⟩
  intro v i j hij hi
  have hk := oracleEvaln_bound hi
  have hj := hk.trans_le hij
  cases i <;> cases j <;> simp_all [oracleEvaln.eq_def, Nat.lt_succ_iff]

private def segment (r : ℚ) : RationalBox 1 := ⟨fun _ => r - 1, fun _ => r⟩

-- A true first disjunct doesn't excuse the second program returning 0, not a rational code.
example : ¬ ComputesTermsOn (segment 0) (fun x _ => x 0)
    (.disj (.atom .equalZero .oracle) (.atom .positive .zero)) := by
  intro h
  obtain ⟨q, hq, _⟩ := h.2 (fun _ => 0) (by intro i; norm_num [segment]) (fun _ => 0)
    (by intro j i; simp; positivity) 0
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec hq
  cases m <;> simp [oracleEvaln.eq_def] at hm
  have he := Encodable.encodek q
  rw [← hm] at he
  have h0 : Encodable.decode (α := ℚ) 0 = none := by decide
  simp [h0] at he

-- The exact solution at the upper endpoint of [−1, 0] forces a δ-sat response.
example {run : ℕ →. Bool} (h : IsDeltaComplete 1 run) :
    true ∈ run (problemCode (segment 0) (.atom .equalZero .oracle)) := by
  obtain ⟨b, hb, hc⟩ := h.2.2 _ _ _ _ (identity_valid (segment 0) .equalZero)
  cases b with
  | true => exact hb
  | false =>
    exfalso
    apply hc
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i
      norm_num [segment]
    · norm_num [PositiveFormula.Holds, Comparison.Holds]

-- On [−2, −1] even the weakening x > −1 fails, forcing an unsat response.
example {run : ℕ →. Bool} (h : IsDeltaComplete 1 run) :
    false ∈ run (problemCode (segment (-1)) (.atom .positive .oracle)) := by
  obtain ⟨b, hb, hc⟩ := h.2.2 _ _ _ _ (identity_valid (segment (-1)) .positive)
  cases b with
  | false => exact hb
  | true =>
    obtain ⟨x, hx, ht⟩ := hc
    have hu := (hx 0).2
    norm_num [segment] at hu
    norm_num [PositiveFormula.Holds, Comparison.Holds] at ht
    exact (not_lt_of_ge hu ht).elim

-- On [−1, 0] the same strict comparison instead admits both answers.
example : ComputesTermsOn (segment 0) (fun x _ => x 0) (.atom .positive .oracle) ∧
    Answer.unsat.Correct (.atom .positive OracleCode.oracle) (segment 0) (fun x _ => x 0) 1 ∧
    Answer.deltaSat.Correct (.atom .positive OracleCode.oracle) (segment 0) (fun x _ => x 0) 1 := by
  refine ⟨identity_valid _ _, (both_answers_correct_iff ..).mpr ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, ht⟩
    have hu := (hx 0).2
    norm_num [segment] at hu
    norm_num [PositiveFormula.Holds, Comparison.Holds] at ht
    exact not_lt_of_ge hu ht
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i
      norm_num [segment]
    · norm_num [PositiveFormula.Holds, Comparison.Holds]

end CSLibExtTest.Computability.Decidability.DeltaSMT
