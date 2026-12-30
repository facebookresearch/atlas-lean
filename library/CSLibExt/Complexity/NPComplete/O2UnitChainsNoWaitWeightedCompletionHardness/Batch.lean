/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionDefs
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Slots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Two-machine no-wait windows and slots

Windows beginning at either tick of a slot use its second tick. Conversely the two
jobs in a full slot can visit the machines in opposite orders.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

open UnitChainPacking Finset

/-- Two adjacent starts cover the odd tick of the slot containing the earlier start. -/
theorem common_tick {x y : ℕ} (h : x + 1 = y ∨ y + 1 = x) :
    x = 2 * (min x y / 2) + 1 ∨ y = 2 * (min x y / 2) + 1 := by
  omega

/-- With arbitrary natural weights and arcs, feasibility at twice a natural bound is
equivalent to scheduling the jobs in slots of capacity two at the original bound. -/
theorem feasible_iff_slots (w : List ℕ) (A : List (ℕ × ℕ)) (K : ℕ) :
    O2UnitChainsNoWaitWeightedCompletionFeasible (w, A, 2 * K) ↔ Schedulable 2 w A K := by
  unfold O2UnitChainsNoWaitWeightedCompletionFeasible
  dsimp only
  constructor
  · rintro ⟨σ, ⟨hm, _, hp⟩, ha, hc⟩
    let u (j : Fin w.length) := min (σ 0 j) (σ 1 j) / 2
    refine ⟨u, ?_, ?_, ?_⟩
    · have h (j : Fin w.length) : ∃ k, σ k j = 2 * u j + 1 := by
        rcases common_tick (ha j) with hj | hj
        · exact ⟨0, hj⟩
        · exact ⟨1, hj⟩
      choose k hk using h
      intro t
      rw [← Fintype.card_fin 2, ← card_univ]
      apply card_le_card_of_injOn k (fun _ _ => mem_univ _)
      intro i hi j hj hij
      apply hm (k i)
      rw [hk, hij, hk, (mem_filter.mp hi).2, (mem_filter.mp hj).2]
    · intro i j hij
      have h := hp i j hij
      have h₀ := h 0 0
      have h₁ := h 1 0
      have h₂ := h 0 1
      have h₃ := h 1 1
      have := ha i
      dsimp [u]
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      rw [mul_sum]
      refine le_trans (sum_le_sum fun j _ => ?_) hc
      rw [mul_left_comm]
      apply Nat.mul_le_mul_left
      have := ha j
      dsimp [u]
      omega
  · rintro ⟨u, hu, hp, hc⟩
    obtain ⟨e, he⟩ := hu.labels
    let σ (k : Fin 2) (j : Fin w.length) := 2 * u j + (k + e j).val
    have h (k : Fin 2) (j : Fin w.length) :
        2 * u j ≤ σ k j ∧ σ k j < 2 * u j + 2 := by
      have := (k + e j).isLt
      dsimp [σ]
      omega
    have hj (j : Fin w.length) : Function.Injective fun k => σ k j := by
      intro a b hab
      exact add_right_cancel (Fin.ext (Nat.add_left_cancel hab) : a + e j = b + e j)
    have hne (j : Fin w.length) := (hj j).ne (by decide : (0 : Fin 2) ≠ 1)
    refine ⟨σ, ⟨?_, hj, ?_⟩, ?_, ?_⟩
    · intro k i j hij
      have ht : u i = u j := by
        have := h k i
        have := h k j
        omega
      apply he i j ht
      dsimp [σ] at hij
      rw [ht] at hij
      exact add_left_cancel (Fin.ext (Nat.add_left_cancel hij) : k + e i = k + e j)
    · intro i j hij k l
      have := hp i j hij
      have := h k i
      have := h l j
      omega
    · intro j
      have := h 0 j
      have := h 1 j
      have := hne j
      omega
    · refine le_trans ?_ (Nat.mul_le_mul_left 2 hc)
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [mul_left_comm]
      apply Nat.mul_le_mul_left
      have := h 0 j
      have := h 1 j
      omega

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion
