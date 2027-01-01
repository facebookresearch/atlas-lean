/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrderFourAutomorphismNilpotentSeriesKourovka11Problem126

/-!
# A consequence of the positive answer to Kourovka Problem 11.126

The derived length of a finite soluble group with an automorphism of order four is bounded in terms
of the number of fixed points.
-/

open Subgroup
open MathlibExt.GroupTheory.OrderFourAutomorphismNilpotentSeriesKourovka11Problem126Wanted

/-- The derived series of a finite soluble group is trivial after as many steps as the order. -/
private theorem derivedSeries_card_eq_bot (Q : Type*) [Group Q] [Finite Q] [Group.IsSolvable Q] :
    Subgroup.derivedSeries Q (Nat.card Q) = ⊥ := by
  have key : ∀ n, Subgroup.derivedSeries Q n = ⊥ ∨
      Nat.card (Subgroup.derivedSeries Q n) + n ≤ Nat.card Q := by
    intro n
    induction n with
    | zero => exact Or.inr (by simp)
    | succ n ih =>
      by_cases h : Subgroup.derivedSeries Q n = ⊥
      · left
        rw [Subgroup.derivedSeries_succ, h, commutator_bot_left]
      · right
        have hlt : Subgroup.derivedSeries Q (n + 1) < Subgroup.derivedSeries Q n :=
          Group.IsSolvable.commutator_lt_of_ne_bot h
        have hc : Nat.card (Subgroup.derivedSeries Q (n + 1)) <
            Nat.card (Subgroup.derivedSeries Q n) :=
          Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hlt) (Set.toFinite _)
        have := ih.resolve_left h
        omega
  refine (key (Nat.card Q)).resolve_right fun h => ?_
  have : 0 < Nat.card (Subgroup.derivedSeries Q (Nat.card Q)) := Nat.card_pos
  omega

example : ∃ d : ℕ → ℕ, ∀ (m : ℕ) (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∀ φ : MulAut G, orderOf φ = 4 → Nat.card {x : G // φ x = x} ≤ m →
      Subgroup.derivedSeries G (d m) = ⊥ := by
  obtain ⟨h, f, H⟩ := orderFourAutomorphismBoundedSeries_holds
  refine ⟨fun m => f m + 2 + h, fun m G _ _ hG φ hφ hm => ?_⟩
  obtain ⟨M, N, hM, hN, hMN, hi, hNM, hMh⟩ := H m G hG φ hφ hm
  have h1 : Subgroup.derivedSeries G (f m) ≤ N := by
    have h2 := derivedSeries_card_eq_bot (G ⧸ N)
    rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff,
      Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N), eq_bot_iff, ← h2]
    exact Subgroup.derivedSeries_antitone _ hi
  have h2 : Subgroup.derivedSeries G (f m + 2) ≤ M := by
    refine le_trans ?_ hNM
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ]
    exact commutator_mono (commutator_mono h1 h1) ((commutator_le_left _ _).trans h1)
  have h3 : ∀ k, Subgroup.derivedSeries G (f m + 2 + k) ≤ M.lowerCentralSeries k := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      rw [← add_assoc, Subgroup.derivedSeries_succ, lowerCentralSeries_succ]
      exact commutator_mono ih ((Subgroup.derivedSeries_antitone G (Nat.le_add_right _ k)).trans h2)
  exact le_bot_iff.mp ((h3 h).trans hMh.le)
