/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessMemNP

/-!
# Boundary cases for the chain scheduling verifier

An empty schedule works even when the positive budget has a noncanonical encoding.
No certificate should make an out-of-range precedence pair or a missing frame acceptable.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainsUnitTaskTardinessMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness
open MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness
  (PrecedenceUnitTaskTardinessInstance)

private def emptyJobs : PrecedenceUnitTaskTardinessInstance := (([], 2), [])

private def raw : List Bool := delimit (delimit [] ++ [false])

private def badPair : List Bool :=
  bitEncode ((([], 2), [(0, 0)]) : PrecedenceUnitTaskTardinessInstance)

example : raw ≠ bitEncode emptyJobs := by decide

private theorem accepts : chainsUnitTaskTardinessDec raw = true := by
  have hd : bitDecode raw = some emptyJobs := by decide
  simp only [chainsUnitTaskTardinessDec, hd, decide_eq_true_eq]
  unfold emptyJobs
  refine ⟨⟨⟨?_, by decide, by decide, { irrefl := ?_, trans := ?_ }⟩, ?_, ?_⟩,
    fun _ => 0, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Complexity.NPComplete.SequencingToMinimizeWeightedTardiness.WellFormed
    decide
  all_goals first | intro a; exact Fin.elim0 a | decide

private theorem rejects : chainsUnitTaskTardinessDec badPair = false := by
  simp only [badPair, chainsUnitTaskTardinessDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  exact Nat.not_lt_zero _ (h.1.1.2.2.1 (0, 0) (by simp)).1

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval raw.length ∧ R (raw, w)) ∧
    ∀ x ∈ [badPair, []], ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := chainsUnitTaskTardiness_mem_NP
  refine ⟨p, R, hR, (h _).mp accepts, fun x hx w hw => ?_⟩
  have hn : chainsUnitTaskTardinessDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact rejects
    · rfl
  rw [← Bool.not_eq_true]
  exact fun hr => Bool.false_ne_true (hn.symm.trans ((h x).mpr ⟨w, hw, hr⟩))

end CSLibExtTest.Complexity.NPComplete.ChainsUnitTaskTardinessMemNP
