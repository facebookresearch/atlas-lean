/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SplitPairRates
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second moment of the number of split pairs

The mean and the variance bound are finite sums on the uniform family of subsets of a given
cardinality. Their constants do not depend on the sampling fraction.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem flag_moments {α ι : Type*} (S : Finset α) (T : Finset ι)
    (P : ι → α → Prop) [∀ i, DecidablePred (P i)] (q r : ℝ)
    (h1 : ∀ i ∈ T, ((S.filter (P i)).card : ℝ) = S.card * q)
    (h2 : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      ((S.filter fun x => P i x ∧ P j x).card : ℝ) = S.card * q * r) :
    (∑ x ∈ S, ((T.filter (fun i => P i x)).card : ℝ)) = S.card * (T.card * q) ∧
    (∑ x ∈ S, (((T.filter (fun i => P i x)).card : ℝ) - T.card * q) ^ 2) =
      S.card * (T.card * q) * (1 - q + ((T.card : ℝ) - 1) * (r - q)) := by
  classical
  let A i x : ℝ := if P i x then 1 else 0
  let K x : ℝ := ∑ i ∈ T, A i x
  have hK (x : α) : ((T.filter (fun i => P i x)).card : ℝ) = K x := (sum_boole ..).symm
  have hA (i : ι) (hi : i ∈ T) : ∑ x ∈ S, A i x = S.card * q := (sum_boole ..).trans (h1 i hi)
  have hmean : ∑ x ∈ S, K x = S.card * (T.card * q) := by
    dsimp only [K]
    rw [sum_comm, sum_congr rfl hA, sum_const, nsmul_eq_mul]
    ring
  simp_rw [hK]
  refine ⟨hmean, ?_⟩
  have hAA (i j : ι) : (∑ x ∈ S, A i x * A j x) = ((S.filter fun x => P i x ∧ P j x).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro x _
    by_cases hi : P i x <;> by_cases hj : P j x <;> simp [A, hi, hj]
  have hrow (i : ι) (hi : i ∈ T) :
      (∑ j ∈ T, ∑ x ∈ S, A i x * A j x) =
        ((T.card : ℝ) - 1) * (S.card * q * r) + S.card * q := by
    rw [← sum_erase_add _ _ hi]
    have hoff (j : ι) (hj : j ∈ T.erase i) : ∑ x ∈ S, A i x * A j x = S.card * q * r :=
      (hAA i j).trans (h2 i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    rw [sum_congr rfl hoff, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one, hAA i i]
    simp [h1 i hi]
  have hsq : (∑ x ∈ S, K x ^ 2) =
      T.card * (((T.card : ℝ) - 1) * (S.card * q * r) + S.card * q) := by
    simp only [K, pow_two, sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := S) (t := T)]
    rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hmean, hsq,
    sum_const, nsmul_eq_mul]
  ring

/-- How many members of `F` meet `x` in exactly one element. -/
@[expose] public def splitCount {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (x : Finset α) : ℕ := (F.filter fun D => (x ∩ D).card = 1).card

/-- For a uniform `m`-element sample from `U`, with `0 < m < U.card`, the number of split pairs
in a family of disjoint pairs has mean `F.card * pairSplitRate U.card m` and variance at most
twice that mean. Both conclusions are multiplied by the number of samples. -/
public theorem splitCount_moments {α : Type*} [DecidableEq α] (U : Finset α) (F : Finset (Finset α))
    {m : ℕ} (hm : 0 < m) (hmn : m < U.card) (hF : ∀ D ∈ F, D ⊆ U ∧ D.card = 2)
    (hdis : (F : Set (Finset α)).Pairwise Disjoint) :
    let S := U.powersetCard m
    let μ : ℝ := F.card * pairSplitRate U.card m
    (∑ x ∈ S, (splitCount F x : ℝ)) = S.card * μ ∧
      (∑ x ∈ S, ((splitCount F x : ℝ) - μ) ^ 2) ≤ S.card * (2 * μ) := by
  classical
  dsimp only
  obtain hzero | hne := F.eq_empty_or_nonempty
  · subst F
    simp [splitCount]
  let q := pairSplitRate U.card m
  let r := pairSplitRate (U.card - 2) (m - 1)
  have hmoms := flag_moments (U.powersetCard m) F (fun D x => (x ∩ D).card = 1) q r
    (fun D hD => one_split_count_eq_rate U D (hF D hD).1 (hF D hD).2 hmn.le)
    (fun D hD E hE h => two_split_count_eq_rate U D E (hF D hD).1 (hF D hD).2 (hF E hE).1
      (hF E hE).2 (hdis hD hE h) hm hmn)
  refine ⟨hmoms.1, hmoms.2.trans_le ?_⟩
  have hs : 2 * F.card ≤ U.card := by
    have hsize : (F.biUnion id).card = F.card * 2 := by
      rw [card_biUnion (t := id) hdis]
      simp only [id_eq]
      rw [sum_congr rfl (fun D hD => (hF D hD).2), sum_const, smul_eq_mul]
    have hsub : F.biUnion id ⊆ U := biUnion_subset.mpr fun D hD => (hF D hD).1
    have hpop := card_le_card hsub
    omega
  have hs1 := card_pos.mpr hne
  have hsR : (1 : ℝ) ≤ F.card := by exact_mod_cast hs1
  have hnR : (1 : ℝ) < U.card := by exact_mod_cast (by omega : 1 < U.card)
  have hq : 0 ≤ q := by
    dsimp [q, pairSplitRate]
    apply div_nonneg
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hmn.le))
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hgap : ((F.card : ℝ) - 1) * (r - q) ≤ 1 := by
    by_cases hn : 4 ≤ U.card
    · have hr : r - q ≤ 1 / ((U.card : ℝ) - 1) := by
        linarith only [pairSplitRate_after_le hn hm]
      apply (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hsR)).trans
      rw [mul_one_div, div_le_one (by linarith)]
      have hle : F.card ≤ U.card := by omega
      linarith only [(show (F.card : ℝ) ≤ U.card by exact_mod_cast hle)]
    · have hsingle : F.card = 1 := by omega
      simp [hsingle]
  calc
    _ ≤ (U.powersetCard m).card * (F.card * q) * (2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [hq, hgap])
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hq)
    _ = _ := by dsimp only [q]; ring

/-- For a uniform `m`-subset of `U` with `0 < m < U.card` and disjoint pairs `F` in `U`,
the number of samples splitting fewer than half the mean number of pairs, multiplied by the
mean, is at most eight times the sample-space size. -/
public theorem splitCount_lower_tail {α : Type*} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) {m : ℕ} (hm : 0 < m) (hmn : m < U.card)
    (hF : ∀ D ∈ F, D ⊆ U ∧ D.card = 2) (hdis : (F : Set (Finset α)).Pairwise Disjoint) :
    let S := U.powersetCard m
    let μ : ℝ := F.card * pairSplitRate U.card m
    (((S.filter fun x => (splitCount F x : ℝ) < μ / 2).card : ℝ) * μ) ≤ 8 * S.card := by
  classical
  let S := U.powersetCard m
  let μ : ℝ := F.card * pairSplitRate U.card m
  let B := S.filter fun x => (splitCount F x : ℝ) < μ / 2
  change (B.card : ℝ) * μ ≤ 8 * S.card
  by_cases hμ : 0 < μ
  · have hsum : B.card * (μ / 2) ^ 2 ≤ S.card * (2 * μ) := by
      calc
        _ = ∑ _x ∈ B, (μ / 2) ^ 2 := by simp
        _ ≤ ∑ x ∈ B, ((splitCount F x : ℝ) - μ) ^ 2 := by
          apply sum_le_sum
          intro x hx
          have hx' : (splitCount F x : ℝ) < μ / 2 := (mem_filter.mp hx).2
          calc
            _ ≤ (μ - splitCount F x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ = _ := by ring
        _ ≤ ∑ x ∈ S, ((splitCount F x : ℝ) - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ _ := (splitCount_moments U F hm hmn hF hdis).2
    apply le_of_mul_le_mul_right (a := μ) _ hμ
    nlinarith only [hsum]
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hμ)).trans
      (by positivity)

end MathlibExt.GraphTheory.RamseyInducedSizes
