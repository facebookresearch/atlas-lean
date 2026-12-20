/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    precedenceConstrainedSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  simp [precedenceConstrainedSchedulingDec, bitDecode_bitEncode]

/-- Arcs that increase the task index admit no cycle, so they give a strict order. -/
private theorem strictOrder_of_lt (i : PrecedenceConstrainedSchedulingInstance)
    (h : ∀ a ∈ i.2.2.1, a.1 < a.2) (h2 : ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 ≠ b.1) :
    IsStrictOrder (Task i) (Prec i) where
  irrefl _ ha := absurd (h _ ha) (lt_irrefl _)
  trans _ _ _ hab hbc := absurd rfl (h2 _ hab _ hbc)

/-- At most one of two unit tasks runs at any time when they start at `0` and `1`. -/
private theorem staggered (arcs : List (ℕ × ℕ)) (D u : ℕ) :
    (running ([1, 1], 1, arcs, D) ![0, 1] u).card ≤ 1 := by
  show (running ([1, 1], 1, [], 0) ![0, 1] u).card ≤ 1
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- The chain `0 < 1` of unit tasks on one processor is well formed for every deadline `D > 0`. -/
private theorem chain_wf (D : ℕ) (hD : 0 < D) :
    WellFormed (([1, 1], 1, [(0, 1)], D) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨by simp, Nat.one_pos, by simp, strictOrder_of_lt _ (by simp) (by simp), hD⟩

/-- The chain `0 < 1` runs on one processor at times `0` and `1`, by the deadline `2`: accepted. -/
example : precedenceConstrainedSchedulingDec (bitEncode (([1, 1], 1, [(0, 1)], 2) :
    PrecedenceConstrainedSchedulingInstance)) = true := by
  have hf : PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], 2) :=
    ⟨![0, 1], staggered _ _, by unfold taskLength; decide, by unfold Prec taskLength; decide⟩
  simp [precedenceConstrainedSchedulingDec, bitDecode_bitEncode, chain_wf 2 (by decide), hf]

/-- With deadline `1` both tasks start at `0`, so task `1` does not follow task `0`: the
well-formed instance is rejected. -/
example : WellFormed (([1, 1], 1, [(0, 1)], 1) : PrecedenceConstrainedSchedulingInstance) ∧
    precedenceConstrainedSchedulingDec (bitEncode (([1, 1], 1, [(0, 1)], 1) :
      PrecedenceConstrainedSchedulingInstance)) = false := by
  have hf : ¬ PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], 1) := by
    rintro ⟨σ, -, hD, hP⟩
    have h := hP 0 1 (by simp [Prec])
    have e := hD 1
    simp [taskLength] at h e
    omega
  exact ⟨chain_wf 1 (by decide), by
    simp [precedenceConstrainedSchedulingDec, bitDecode_bitEncode, hf]⟩

/-- The processor count matters: two unrelated unit tasks meet deadline `1` on two processors
but not on one, where both would run at time `0`. -/
example : PrecedenceConstrainedSchedulingFeasible ([1, 1], 2, [], 1) ∧
    ¬ PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [], 1) := by
  refine ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp),
    by unfold taskLength; decide, by unfold Prec; decide⟩, ?_⟩
  rintro ⟨σ, hcap, hD, -⟩
  have e0 := hD 0
  have e1 := hD 1
  simp [taskLength] at e0 e1
  have hall : running ([1, 1], 1, [], 1) σ 0 = Finset.univ := by
    ext t; fin_cases t <;> simp [running, taskLength, e0, e1]
  have := hcap 0
  rw [hall] at this
  simp at this

/-- A task of length `2` is malformed, although it alone meets the deadline `2`. -/
example : PrecedenceConstrainedSchedulingFeasible ([2], 1, [], 2) ∧
    ¬ WellFormed (([2], 1, [], 2) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
    by unfold Prec; decide⟩, fun h => absurd (h.1 2 (by simp)) (by decide)⟩

/-- A pair naming a missing task is malformed, although no schedule reads it. -/
example : PrecedenceConstrainedSchedulingFeasible ([1], 1, [(0, 3)], 1) ∧
    ¬ WellFormed (([1], 1, [(0, 3)], 1) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
    by unfold Prec; decide⟩, fun h => absurd (h.2.2.1 (0, 3) (by simp)).2 (by decide)⟩

/-- Listing `(0, 0)` breaks irreflexivity, and no processors or a zero deadline is malformed. -/
example : ¬ WellFormed (([1], 1, [(0, 0)], 1) : PrecedenceConstrainedSchedulingInstance) ∧
    ¬ WellFormed (([1], 0, [], 1) : PrecedenceConstrainedSchedulingInstance) ∧
    ¬ WellFormed (([1], 1, [], 0) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨fun h => h.2.2.2.1.irrefl 0 (by simp [Prec]), fun h => absurd h.2.1 (by decide),
    fun h => absurd h.2.2.2.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceConstrainedSchedulingDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [precedenceConstrainedSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
