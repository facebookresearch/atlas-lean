/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# PRECEDENCE CONSTRAINED SCHEDULING NP membership tests

The tests extract the verifier that NP membership provides and derive from the theorem its answers
on the chain `0 < 1` of two unit tasks on one processor: with deadline `2` a certificate within the
length bound passes, and with deadline `1` no certificate within the bound passes.
`strictOrder_of_lt`, `staggered` and `chain_wf` are copied from the tests of
`PrecedenceConstrainedSchedulingDefs`; the two instances, and the proofs that the first is accepted
and the second rejected, are adapted from those tests. The final example, which extracts the
verifier, is adapted from the tests of `ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling

/-- Arcs that increase the task index admit no cycle, so they give a strict order. -/
private theorem strictOrder_of_lt (i : PrecedenceConstrainedSchedulingInstance)
    (h : ∀ a ∈ i.2.2.1, a.1 < a.2) (h2 : ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 ≠ b.1) :
    IsStrictOrder (Task i) (Prec i) where
  irrefl _ ha := absurd (h _ ha) (lt_irrefl _)
  trans _ _ _ hab hbc := absurd rfl (h2 _ hab _ hbc)

/-- At most one of two unit tasks runs at any time when they start at `0` and `1`. -/
private theorem staggered (arcs : List (ℕ × ℕ)) (D u : ℕ) :
    (running ([1, 1], 1, arcs, D) ![0, 1] u).card ≤ 1 := by
  change (running ([1, 1], 1, [], 0) ![0, 1] u).card ≤ 1
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- The chain `0 < 1` of unit tasks on one processor is well formed for every deadline `D > 0`. -/
private theorem chain_wf (D : ℕ) (hD : 0 < D) :
    WellFormed (([1, 1], 1, [(0, 1)], D) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨by simp, Nat.one_pos, by simp, strictOrder_of_lt _ (by simp) (by simp), hD⟩

/-- The chain `0 < 1` of unit tasks on one processor with deadline `D`. -/
private abbrev chain (D : ℕ) : PrecedenceConstrainedSchedulingInstance := ([1, 1], 1, [(0, 1)], D)

/-- With deadline `2` the tasks run at times `0` and `1`: accepted. -/
private theorem chain_two_accepted :
    precedenceConstrainedSchedulingDec (bitEncode (chain 2)) = true := by
  have hf : PrecedenceConstrainedSchedulingFeasible (chain 2) :=
    ⟨![0, 1], staggered _ _, by unfold taskLength; decide, by unfold Prec taskLength; decide⟩
  simp [precedenceConstrainedSchedulingDec, bitDecode_bitEncode, chain_wf 2 (by decide), hf]

/-- With deadline `1` both tasks start at `0`, so task `1` does not follow task `0`: rejected. -/
private theorem chain_one_rejected :
    precedenceConstrainedSchedulingDec (bitEncode (chain 1)) = false := by
  have hf : ¬ PrecedenceConstrainedSchedulingFeasible (chain 1) := by
    rintro ⟨σ, -, hD, hP⟩
    have h := hP 0 1 (by simp [Prec])
    have e := hD 1
    simp [taskLength] at h e
    omega
  simp [precedenceConstrainedSchedulingDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 2)).length ∧
      R (bitEncode (chain 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (chain 1)).length →
      R (bitEncode (chain 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := precedenceConstrainedScheduling_mem_NP
  refine ⟨p, R, hR, (h _).mp chain_two_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (chain 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [chain_one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingMemNP
