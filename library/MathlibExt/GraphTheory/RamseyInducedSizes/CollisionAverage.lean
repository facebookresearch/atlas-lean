/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.DegreeCollision
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Degree collision counts over random restrictions

All but a small set of vertices have few close neighbourhoods. For the other ordered pairs,
anticoncentration bounds the chance of a degree collision. The averaged count includes diagonal
pairs, so its contribution at a vertex is exactly the size of its degree class.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem near_pairs {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {d q b : ℕ} (hr : RichOn G U d q b) (hq : 0 < q) (hd : q ≤ d)
    {η : ℝ} (hη : (q : ℝ) ^ 2 * η ≤ 1) :
    (∑ u ∈ U, (U.filter fun v => ((disagreements G U {u} {v}).card : ℝ) < η * U.card).card) ≤
      2 * b * U.card := by
  let B := thinVertices G.Adj U U q
  have hBU : B ⊆ U := filter_subset _ _
  have hBb : B.card ≤ b := (card_le_card subset_union_left).trans
    (hr U Subset.rfl (Nat.le_mul_of_pos_left _ (hq.trans_le hd)))
  let near u v := ((disagreements G U {u} {v}).card : ℝ) < η * U.card
  have hrow (u : V) (hu : u ∈ U) :
      (U.filter (near u)).card ≤ (if u ∈ B then U.card else 0) + b := by
    by_cases h : u ∈ B
    · rw [ite_eq_left h]
      exact (card_filter_le ..).trans (Nat.le_add_right ..)
    · rw [ite_eq_right h, zero_add]
      let W := common G U {u}
      have hw : U.card ≤ q * W.card := by
        have hu' : ¬q * (U.filter (G.Adj u)).card < U.card := fun hh => h (mem_filter.mpr ⟨hu,hh⟩)
        simpa only [W, common, mem_singleton, forall_eq] using le_of_not_gt hu'
      have hW := hr W (filter_subset _ _) (hw.trans (Nat.mul_le_mul_right _ hd))
      apply le_trans _ hW
      apply card_le_card
      intro v hv
      obtain ⟨hvU, hn⟩ := mem_filter.mp hv
      apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hvU, ?_⟩
      have hdiff := card_le_card (missing_subset_disagreements G U {u} {v} (by simp)
        (mem_singleton_self v))
      apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hdiff)
      have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have htr : (q : ℝ) * (η * U.card) ≤ W.card := by
        apply le_of_mul_le_mul_left (a := (q : ℝ)) _ hqr
        nlinarith only [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) U.card),
          (show (U.card : ℝ) ≤ q * (W.card : ℝ) by exact_mod_cast hw)]
      exact_mod_cast (mul_lt_mul_of_pos_left (show ((disagreements G U {u} {v}).card : ℝ) <
        η * U.card from hn) hqr).trans_le htr
  change (∑ u ∈ U, (U.filter (near u)).card) ≤ _
  calc
    _ ≤ ∑ u ∈ U, ((if u ∈ B then U.card else 0) + b) := sum_le_sum hrow
    _ = B.card * U.card + U.card * b := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hBU]
      simp
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right U.card hBb]

/-- Total number of ordered pairs of vertices of `U` with equal degrees into `X`. -/
@[expose] public def collisionCount {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X : Finset V) : ℕ := ∑ u ∈ U,
  (U.filter fun v => (X.filter (G.Adj u)).card = (X.filter (G.Adj v)).card).card

/-- In a set `U` rich at denominators `d ≥ q > 0` with `b` exceptions, let `N = U.card` and
sample `m > 0` vertices with `η N ≤ m ≤ N/2`, where `η > 0` and `q² η ≤ 1`. The expected number
of ordered degree collisions is at most `2 b N + 20 N² / (η √N)`. Both sides are summed over
the sample space. -/
public theorem sum_degree_collisions {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {d q b m : ℕ} (hr : RichOn G U d q b)
    (hq : 0 < q) (hd : q ≤ d) {η : ℝ} (hη : 0 < η) (heta : (q : ℝ) ^ 2 * η ≤ 1)
    (hm : 0 < m) (hhalf : 2 * m ≤ U.card) (hmlo : η * U.card ≤ m) :
    (∑ x ∈ U.powersetCard m, (collisionCount G U x : ℝ)) ≤ (U.powersetCard m).card *
      (2 * b * U.card + 20 * (U.card : ℝ)^2 / (η * Real.sqrt U.card)) := by
  let S := U.powersetCard m
  let near u v := ((disagreements G U {u} {v}).card : ℝ) < η * U.card
  let flags (x : Finset V) u v : ℝ := if (x.filter (G.Adj u)).card = (x.filter (G.Adj v)).card
    then 1 else 0
  let c : ℝ := 20 / (η * Real.sqrt U.card)
  have hn : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hsum (x : Finset V) : (collisionCount G U x : ℝ) = ∑ u ∈ U, ∑ v ∈ U, flags x u v := by
    simp only [collisionCount, Nat.cast_sum, flags, sum_boole]
  have hxy (u v : V) : (∑ x ∈ S, flags x u v) ≤
      (S.card : ℝ) * ((if near u v then 1 else 0) + c) := by
    dsimp only [flags]
    rw [sum_boole]
    by_cases h : near u v
    · rw [ite_eq_left h, mul_add, mul_one]
      exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_filter_le ..))
        (mul_nonneg (Nat.cast_nonneg _) hc)
    · dsimp only [c]
      rw [ite_eq_right h, zero_add, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [degree_collision_bound G U u v hη hm hhalf hmlo (le_of_not_gt h)]
  have hnrs := near_pairs G U hr hq hd heta
  calc
    _ = ∑ u ∈ U, ∑ v ∈ U, ∑ x ∈ S, flags x u v := by
      simp_rw [hsum]
      rw [sum_comm]
      apply sum_congr rfl
      exact fun _ _ => sum_comm
    _ ≤ ∑ u ∈ U, ∑ v ∈ U, (S.card : ℝ) * ((if near u v then 1 else 0) + c) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => hxy u v
    _ = S.card * ((∑ u ∈ U, ((U.filter (near u)).card : ℝ)) + U.card * (U.card * c)) := by
      simp only [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hcast : (∑ u ∈ U, ((U.filter (near u)).card : ℝ)) ≤ 2 * b * (U.card : ℝ) := by
        exact_mod_cast hnrs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply add_le_add hcast
      dsimp only [c]
      exact le_of_eq (by ring)

end MathlibExt.GraphTheory.RamseyInducedSizes
