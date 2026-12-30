/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Chemistry.Cheminformatics.SelfiesIndex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the SELFIES branch and ring index

The table, zero padding and the index on small queues; the bounds $1 \le N \le 16^{\ell}$ for
$\ell \in \{1, 2, 3\}$; and activity at the start state and at $\mathbf{X}_1$ and $\mathbf{X}_2$.
-/

namespace Domains.Chemistry.Cheminformatics.SelfiesIndexTest

open Domains.Chemistry.Cheminformatics.SelfiesIndex

/-- The table on three symbols, one of them outside it. -/
example : indexDigit "[Ring1]" = 1 ∧ indexDigit "[P]" = 15 ∧ indexDigit "[Xe]" = 0 := by
  decide

/-- Missing symbols count as the digit zero, and popping leaves the rest of the queue. -/
example : popDigits 3 ["[Ring1]"] = ([1, 0, 0], []) ∧
    popDigits 1 ["[P]", "[C]"] = ([15], ["[C]"]) := by
  decide

/-- Two digits `1` and `15` give `N = 1 + 16 + 15 = 32`; an empty queue gives `N = 1`. -/
example : index 2 ["[Ring1]", "[P]"] = 32 ∧ index 3 [] = 1 := by
  decide

/-- Every digit is at most `15`. -/
theorem indexDigit_le (s : String) : indexDigit s ≤ 15 := by
  unfold indexDigit
  split <;> norm_num

/-- Every popped digit is at most `15`. -/
theorem popDigits_getD_le (ℓ : ℕ) (q : List String) (k : ℕ) :
    (popDigits ℓ q).1.getD k 0 ≤ 15 := by
  unfold popDigits
  rw [List.getD_eq_getElem?_getD]
  rcases h : (List.ofFn fun k : Fin ℓ ↦ (q[k.val]?.map indexDigit).getD 0)[k]? with _ | d
  · simp
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
    simp only [List.getElem_ofFn, Option.getD_some]
    rcases q[k]? with _ | s
    · simp
    · exact indexDigit_le s

/-- For `ℓ ∈ {1, 2, 3}` the index lies in `{1, …, 16 ^ ℓ}`. -/
example (ℓ : ℕ) (hℓ : ℓ ∈ ({1, 2, 3} : Finset ℕ)) (q : List String) :
    1 ≤ index ℓ q ∧ index ℓ q ≤ 16 ^ ℓ := by
  refine ⟨by unfold index; omega, ?_⟩
  have h : ∀ k, ((popDigits ℓ q).1[k]?).getD 0 ≤ 15 := fun k ↦ by
    simpa [List.getD_eq_getElem?_getD] using popDigits_getD_le ℓ q k
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl <;> unfold index <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ] <;>
    norm_num [List.getD_eq_getElem?_getD] <;> omega

/-- A branch symbol at the start state, as in `[Branch1][C]`, is skipped. -/
example : ¬ IsActiveBranch none := by
  simp [IsActiveBranch]

/-- A branch symbol is skipped at `X₁` and active at `X₂`. -/
example : ¬ IsActiveBranch (some 0) ∧ IsActiveBranch (some 1) := by
  simp [IsActiveBranch]

/-- A ring symbol is skipped at the start state and active at `X₁`. -/
example : ¬ IsActiveRing none ∧ IsActiveRing (some 0) := by
  simp [IsActiveRing]

end Domains.Chemistry.Cheminformatics.SelfiesIndexTest
