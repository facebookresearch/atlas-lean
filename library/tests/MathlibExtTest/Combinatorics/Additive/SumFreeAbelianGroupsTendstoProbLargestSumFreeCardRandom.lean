/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsTendstoProbLargestSumFreeCardRandom
import Mathlib.Data.ZMod.Basic

/-!
# A fair random subset of a group of even order

In the product of a two-element group and a cyclic group of order `n + 1`, an entire
coset gives a sum-free set of size `n + 1`. The theorem therefore places the maximum
in a fair random subset within ten percent of `(n + 1) / 2` with probability tending to one.
-/

namespace MathlibExtTest.Combinatorics.Additive
namespace SumFreeAbelianGroupsTendstoProbLargestSumFreeCardRandom

open MetaMathlibExt Finset Filter

private abbrev G (n : ℕ) := ZMod 2 × ZMod (n + 1)

private lemma group_order (n : ℕ) : Fintype.card (G n) = 2 * (n + 1) := by
  simp [G, Fintype.card_prod]

private lemma maximum (n : ℕ) : largestSumFreeCard (Set.univ : Set (G n)) = n + 1 := by
  classical
  let B : Finset (G n) := {1} ×ˢ univ
  have hB : IsSumFreeSet (B : Set (G n)) := by
    rintro ⟨x, i⟩ hx ⟨y, j⟩ hy h
    have hx' : 1 = x := by simpa [B] using hx
    have hy' : 1 = y := by simpa [B] using hy
    have : 1 = x + y := by simpa [B] using h
    subst x
    subst y
    revert this
    decide
  have hc : B.card = n + 1 := by simp [B, ZMod.card]
  have upper (T : Finset (G n)) (ht : IsSumFreeSet (T : Set (G n))) : T.card ≤ n + 1 := by
    obtain h | ⟨x, hx⟩ := T.eq_empty_or_nonempty
    · simp [h]
    let f : G n ↪ G n := ⟨(x + ·), fun _ _ h => add_left_cancel h⟩
    have hd : Disjoint T (T.map f) := by
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy'
      exact ht x hx z hz hy
    have hle := card_le_univ (T ∪ T.map f)
    rw [card_union_of_disjoint hd, card_map, group_order] at hle
    omega
  refine le_antisymm (csSup_le' ?_) (le_csSup ⟨n + 1, ?_⟩ ⟨B, Set.subset_univ _, hB, hc⟩)
  all_goals rintro _ ⟨T, _, hT, rfl⟩; exact upper T hT

example : Tendsto (fun n : ℕ => ∑ S : Finset (G n),
    (1 / 2 : ℝ) ^ (2 * (n + 1)) *
      (if |(largestSumFreeCard (S : Set (G n)) : ℝ) - (n + 1) / 2| ≤ (n + 1) / 20 then 1 else 0))
    atTop (nhds 1) := by
  obtain ⟨C, _, hC⟩ := tendsto_prob_largestSumFreeCard_random G
    (fun i j hij => by simp only [group_order]; omega)
    (fun i j _ => by
      simp only [maximum, group_order, Nat.cast_mul, Nat.cast_add_one]
      field_simp) (1 / 10) (by norm_num)
  have htop : Tendsto (fun n => (Fintype.card (G n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_atTop (fun i j hij => by
      simp only [group_order]; omega))
  have hsmall := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htop)).const_mul C)
  have hrate : ∀ᶠ n in atTop, C * (Fintype.card (G n) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have h := hsmall.eventually (gt_mem_nhds (by norm_num : C * 0 < (1 / 2 : ℝ)))
    filter_upwards [h] with n hn
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
    exact hn.le
  refine (hC (fun _ => 1 / 2) hrate (fun _ => by norm_num)).congr (fun n => ?_)
  apply sum_congr rfl
  intro S _
  have h := card_le_univ S
  rw [group_order] at h
  rw [maximum, group_order]
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le h,
    Nat.cast_add_one]
  ring_nf

end SumFreeAbelianGroupsTendstoProbLargestSumFreeCardRandom
end MathlibExtTest.Combinatorics.Additive
