/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumFillInDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumFillInInstance) :
    minimumFillInDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumFillInFeasible i := by
  simp [minimumFillInDec, bitDecode_bitEncode]

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`; bound `K`. -/
private abbrev c4 (K : ℕ) : MinimumFillInInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], K)

/-- Adjacency in an augmented graph, as a decidable condition on the two edge lists. -/
private theorem adj_aug (i : MinimumFillInInstance) (added : List (ℕ × ℕ)) (a b : Fin i.1) :
    (GraphAug i added).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ i.2.1 ++ added ∨ ((b : ℕ), (a : ℕ)) ∈ i.2.1 ++ added) :=
  SimpleGraph.fromRel_adj _ _ _

set_option synthInstance.maxSize 1024 in
/-- Adding the chord `0 - 2` makes the 4-cycle chordal: `1, 3, 0, 2` is then a perfect
elimination ordering. -/
private theorem c4_one_feasible : MinimumFillInFeasible (c4 1) := by
  refine ⟨[1, 3, 0, 2], by decide, [(0, 2)], by decide, by decide, by decide, ?_⟩
  simp only [adj_aug]
  decide

set_option synthInstance.maxSize 1024 in
/-- With no added edge, the first vertex of any ordering has its two neighbors on the cycle
after it, and they are not adjacent. -/
private theorem c4_zero_infeasible : ¬ MinimumFillInFeasible (c4 0) := by
  rintro ⟨ord, hperm, added, -, hlen, -, hpeo⟩
  have hadd : added = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
  subst hadd
  have hmem : ∀ x, x ∈ ord := fun x => hperm.mem_iff.mpr (List.mem_finRange x)
  obtain ⟨v, rest, rfl⟩ : ∃ v rest, ord = v :: rest := by
    cases ord with
    | nil => exact absurd (hmem 0) (by simp)
    | cons v rest => exact ⟨v, rest, rfl⟩
  have hidx : ∀ x, x ≠ v → (v :: rest).idxOf v < (v :: rest).idxOf x := fun x hx => by
    rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hx)]
    omega
  have key : ∀ a b, a ≠ b → a ≠ v → b ≠ v → (GraphAug (c4 0) []).Adj v a →
      (GraphAug (c4 0) []).Adj v b → (GraphAug (c4 0) []).Adj a b :=
    fun a b hab ha hb => hpeo v a b hab (hidx a ha) (hidx b hb)
  revert key
  simp only [adj_aug]
  fin_cases v <;> decide

/-- The decision problem accepts the encoding of `c4 1`. -/
example : minimumFillInDec (bitEncode (c4 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, c4_one_feasible⟩

/-- It rejects the encoding of the well-formed instance `c4 0`. -/
example : WellFormed (c4 0) ∧ minimumFillInDec (bitEncode (c4 0)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [minimumFillInDec, bitDecode_bitEncode, c4_zero_infeasible]⟩

/-- An added edge may not repeat an edge of the graph, even in reverse. -/
example : ¬ (∀ e ∈ ([(1, 0)] : List (ℕ × ℕ)), e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 ∧
    (e.2, e.1) ∉ ([(1, 0)] : List (ℕ × ℕ)) ∧ (e.2, e.1) ∉ (c4 1).2.1 ∧ e ∉ (c4 1).2.1) := by
  decide

set_option synthInstance.maxSize 1024 in
/-- Malformed: an edge listed in both orientations. The graph, a single edge, needs no fill-in,
so `WellFormed` is what rejects the instance. -/
example : MinimumFillInFeasible (2, [(0, 1), (1, 0)], 0) ∧
    minimumFillInDec (bitEncode ((2, [(0, 1), (1, 0)], 0) : MinimumFillInInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0) : MinimumFillInInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨[0, 1], by decide, [], by decide, by decide, by decide, ?_⟩, ?_⟩
  · simp only [adj_aug]
    decide
  · simp [minimumFillInDec, bitDecode_bitEncode, hw]

/-- Malformed: a self-loop, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(1, 1)], 0) : MinimumFillInInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 0) : MinimumFillInInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumFillInDec [true] = false := by
  have h : bitDecode (α := MinimumFillInInstance) [true] = none := rfl
  simp [minimumFillInDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
