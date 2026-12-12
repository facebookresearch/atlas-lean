/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceSchedulingDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling

open PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    twoProcessorChainPrecedenceSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  simp [twoProcessorChainPrecedenceSchedulingDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (i : ℕ) :
    ¬ Relation.TransGen (fun i j => (i, j) ∈ l) i i := by
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ l) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hi => lt_irrefl i (key i i hi)

open PrecedenceConstrainedScheduling (Task taskLength Prec running)

/-- Tasks of lengths `2` and `1`, two processors, the arcs `arcs`, deadline `D`. -/
private abbrev two (arcs : List (ℕ × ℕ)) (D : ℕ) : PrecedenceConstrainedSchedulingInstance :=
  ([2, 1], 2, arcs, D)

/-- Two tasks never exceed two processors. -/
private theorem two_card (arcs : List (ℕ × ℕ)) (D : ℕ) (σ : Task (two arcs D) → ℕ) (u : ℕ) :
    (running (two arcs D) σ u).card ≤ (two arcs D).2.1 :=
  (Finset.card_le_univ _).trans (by simp)

private theorem chain_wellFormed (D : ℕ) (hD : 0 < D) : WellFormed (two [(0, 1)] D) :=
  ⟨rfl, by simp, ⟨by simp, by simp, by simp, by simp, acyclic_of_lt _ (by simp)⟩, hD⟩

/-- Task `1` follows task `0`, which runs on `[0, 2)`, and ends at `3`. -/
private theorem chain_three : PrecedenceConstrainedSchedulingFeasible (two [(0, 1)] 3) :=
  ⟨fun t => if t.1 = 0 then 0 else 2, two_card _ _ _, by unfold taskLength; decide,
    by unfold Prec taskLength; decide⟩

/-- Task `1` cannot start before `2`, so it misses the deadline `2`. -/
private theorem chain_two : ¬ PrecedenceConstrainedSchedulingFeasible (two [(0, 1)] 2) := by
  rintro ⟨σ, -, hD, hP⟩
  have h := hP ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec])
  have e := hD ⟨1, by decide⟩
  change σ _ + 2 ≤ σ _ at h
  change σ _ + 1 ≤ 2 at e
  omega

/-- Without the arc both tasks run at once and finish by `2`. -/
example : PrecedenceConstrainedSchedulingFeasible (two [] 2) :=
  ⟨fun _ => 0, two_card _ _ _, by unfold taskLength; decide, by unfold Prec; decide⟩

/-- The decision problem accepts the encoding of the chain with deadline `3`. -/
example : twoProcessorChainPrecedenceSchedulingDec (bitEncode (two [(0, 1)] 3)) = true := by
  simp [twoProcessorChainPrecedenceSchedulingDec, bitDecode_bitEncode,
    chain_wellFormed 3 (by decide), chain_three]

/-- It rejects the encoding of the well-formed chain with deadline `2`. -/
example : WellFormed (two [(0, 1)] 2) ∧
    twoProcessorChainPrecedenceSchedulingDec (bitEncode (two [(0, 1)] 2)) = false :=
  ⟨chain_wellFormed 2 (by decide), by
    simp [twoProcessorChainPrecedenceSchedulingDec, bitDecode_bitEncode, chain_two]⟩

/-- Malformed: task `0` has the two immediate successors `1` and `2`, which is no chain; the
three unit tasks still fit by `2`. -/
example : PrecedenceConstrainedSchedulingFeasible ([1, 1, 1], 2, [(0, 1), (0, 2)], 2) ∧
    ¬ WellFormed (([1, 1, 1], 2, [(0, 1), (0, 2)], 2) :
      PrecedenceConstrainedSchedulingInstance) := by
  refine ⟨⟨fun t => if t.1 = 0 then 0 else 1, fun u => ?_, by unfold taskLength; decide,
    by unfold Prec taskLength; decide⟩, fun h => ?_⟩
  · rcases (show u = 0 ∨ u = 1 ∨ 2 ≤ u by omega) with rfl | rfl | hu
    · unfold running taskLength; decide
    · unfold running taskLength; decide
    · refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ => ?_)).trans_le
        (Nat.zero_le _)
      have : taskLength ([1, 1, 1], 2, [(0, 1), (0, 2)], 2) t = 1 := by
        unfold taskLength; fin_cases t <;> rfl
      rw [this]
      dsimp only
      split_ifs <;> omega
  · exact absurd (h.2.2.1.2.2.1 (0, 1) (by simp) (0, 2) (by simp) rfl) (by decide)

/-- Malformed: three processors, though the instance is feasible. -/
example : ¬ WellFormed (([2, 1], 3, [(0, 1)], 3) : PrecedenceConstrainedSchedulingInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorChainPrecedenceSchedulingDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [twoProcessorChainPrecedenceSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling
