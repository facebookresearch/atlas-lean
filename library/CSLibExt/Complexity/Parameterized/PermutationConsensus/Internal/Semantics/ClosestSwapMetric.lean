/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapWords

/-! # Closest Swap Metric -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

private lemma within_swap_step (x y : List ℕ) (t : ℕ) :
    within (.moves .swap) x y (t+1) = true ↔
      x = y ∨ ∃ z ∈ neighbors .swap x, within (.moves .swap) z y t = true := by
  rw [within]
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]

lemma within_swap_factors {n : ℕ} (p q : Perm (Fin n)) (d : ℕ) :
    within (.moves .swap) (permWord p) (permWord q) d = true ↔
      ∃ ms : List (Perm (Fin n)), p * ms.prod = q ∧ ms.length ≤ d ∧ ∀ t ∈ ms, t.IsSwap := by
  constructor
  · intro h
    induction d generalizing p with
    | zero =>
      have he : permWord p = permWord q := by simpa only [within, beq_iff_eq] using h
      exact ⟨[], by simpa only [List.prod_nil, mul_one] using permWord_injective n he,
        le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | succ d ih =>
      obtain he | ⟨z, hz, hd⟩ := (within_swap_step _ _ d).mp h
      · exact ⟨[], by simpa only [List.prod_nil, mul_one] using permWord_injective n he,
          Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim⟩
      · obtain ⟨t, ht, rfl⟩ := (neighbors_permWord_swap p z).mp hz
        obtain ⟨ms, hprod, hlen, hswap⟩ := ih (p*t) hd
        refine ⟨t::ms, ?_, Nat.succ_le_succ hlen, ?_⟩
        · simpa only [List.prod_cons, mul_assoc] using hprod
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | h
          · exact ht
          · exact hswap s h
  · rintro ⟨ms, hprod, hlen, hswap⟩
    induction ms generalizing p d with
    | nil =>
      simp only [List.prod_nil, mul_one] at hprod
      subst q
      cases d with
      | zero => simp only [within, beq_self_eq_true]
      | succ d => exact (within_swap_step _ _ d).mpr (Or.inl rfl)
    | cons t ms ih =>
      cases d with
      | zero => simp at hlen
      | succ d =>
        have ht := hswap t List.mem_cons_self
        have hz : permWord (p*t) ∈ neighbors .swap (permWord p) :=
          (neighbors_permWord_swap _ _).mpr ⟨t,ht,rfl⟩
        have hnext : within (.moves .swap) (permWord (p*t)) (permWord q) d = true :=
          ih (p*t) d (by simpa only [List.prod_cons, mul_assoc] using hprod)
            (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hlen)
            (fun t ht => hswap t (List.mem_cons_of_mem _ ht))
        exact (within_swap_step _ _ d).mpr (Or.inr ⟨_, hz, hnext⟩)

lemma within_swap_moveCount {n : ℕ} (p q : Perm (Fin n)) (d : ℕ) :
    within (.moves .swap) (permWord p) (permWord q) d = true ↔ moveCount (p⁻¹*q) ≤ d := by
  rw [within_swap_factors, moveCount_le_iff_swap_factors]
  constructor
  · rintro ⟨ms, h, hc, ht⟩
    refine ⟨ms, ?_, hc, ht⟩
    rw [← h, inv_mul_cancel_left]
  · rintro ⟨ms, h, hc, ht⟩
    refine ⟨ms, ?_, hc, ht⟩
    rw [h, mul_inv_cancel_left]

end Cslib.Complexity.PermutationConsensus.ClosestSearch
