/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Nested uniform samples from a reservoir

Every inner sample occurs in the same number of outer samples. Consequently any event depending
only on the inner set has exactly the same frequency after two-stage and direct sampling.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Count an event `P` on `m`-subsets of `U` by sampling an outer set of size `k ≥ m` and then
an inner set of size `m`. Each favorable inner set is counted `(U.card - m).choose (k - m)`
times. -/
public theorem two_stage_count {V : Type*} (U : Finset V) {m k : ℕ} (hmk : m ≤ k)
    (P : Finset V → Prop) [DecidablePred P] :
    (∑ R ∈ U.powersetCard k, ((R.powersetCard m).filter P).card) =
      ((U.powersetCard m).filter P).card * (U.card - m).choose (k - m) := by
  classical
  let O := U.powersetCard k
  let I := (U.powersetCard m).filter P
  let rel (R D : Finset V) := D ⊆ R
  have hrow (R : Finset V) (hR : R ∈ O) : I.bipartiteAbove rel R = (R.powersetCard m).filter P := by
    ext D
    simp only [bipartiteAbove, I, rel, mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.trans (mem_powersetCard.mp hR).1, h.1.2⟩, h.2⟩, h.1.1⟩⟩
  have hcol (D : Finset V) (hD : D ∈ I) : (O.bipartiteBelow rel D).card =
      (U.card - m).choose (k - m) := by
    obtain ⟨hDU, hDm⟩ := mem_powersetCard.mp (mem_filter.mp hD).1
    change ((U.powersetCard k).filter (D ⊆ ·)).card = _
    rw [card_filter_powersetCard_subset D U k hDU (hDm ▸ hmk), hDm]
  calc
    _ = ∑ R ∈ O, (I.bipartiteAbove rel R).card :=
      sum_congr rfl fun R hR => congrArg card (hrow R hR).symm
    _ = ∑ D ∈ I, (O.bipartiteBelow rel D).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ = _ := by rw [sum_congr rfl hcol]; simp [I]

/-- Conditional success on `k`-subsets transfers to the marginal distribution on `m`-subsets:
if at least `3/4` of all outer sets in `U` are good and at least `1/3` of their inner samples
satisfy `P`, at least `1/4` of all `m`-subsets satisfy `P`. Here `m ≤ k ≤ U.card`. -/
public theorem quarter_of_two_stage {V : Type*} (U : Finset V) {m k : ℕ} (hmk : m ≤ k)
    (hk : k ≤ U.card) (G : Finset (Finset V)) (hG : G ⊆ U.powersetCard k)
    (P : Finset V → Prop) [DecidablePred P] (houter : 3 * (U.powersetCard k).card ≤ 4 * G.card)
    (hinner : ∀ R ∈ G, k.choose m ≤ 3 * ((R.powersetCard m).filter P).card) :
    (U.powersetCard m).card ≤ 4 * ((U.powersetCard m).filter P).card := by
  let O := U.powersetCard k
  let c (R : Finset V) := ((R.powersetCard m).filter P).card
  have hsum : G.card * k.choose m ≤ 3 * ∑ R ∈ O, c R := by
    calc
      _ = ∑ _R ∈ G, k.choose m := by simp
      _ ≤ ∑ R ∈ G, 3 * c R := sum_le_sum hinner
      _ ≤ ∑ R ∈ O, 3 * c R := sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => Nat.zero_le _
      _ = _ := (mul_sum ..).symm
  have htotal := Nat.choose_mul (n := U.card) hmk
  have hcond := two_stage_count U hmk P
  change (∑ R ∈ O, c R) = _ at hcond
  rw [hcond] at hsum
  rw [card_powersetCard] at houter ⊢
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show k - m ≤ U.card - m by omega))
  nlinarith only [Nat.mul_le_mul_right (k.choose m) houter, hsum, htotal]

end MathlibExt.GraphTheory.RamseyInducedSizes
