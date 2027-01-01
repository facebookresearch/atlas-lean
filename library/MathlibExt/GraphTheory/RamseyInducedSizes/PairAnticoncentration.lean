/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PairCellAverage
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import MathlibExt.Combinatorics.LittlewoodOfford
import MathlibExt.GraphTheory.RamseyInducedSizes.WeightMatching
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anticoncentration for fixed-size samples with disjoint unequal-weight pairs

The atom bound is uniform in the sample size. It uses exact counting, a second moment for split
pairs and Sperner's theorem; it does not require a normal approximation.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem middle_le_one (j : ℕ) : middleLayerFraction j ≤ 1 := by
  rw [middleLayerFraction, div_le_one (by positivity)]
  exact_mod_cast Nat.choose_le_two_pow j (j / 2)

private theorem scaled_middle_le {μ : ℝ} (hμ : 0 ≤ μ) {j : ℕ} (hj : μ / 2 ≤ j) :
    Real.sqrt μ * middleLayerFraction j ≤ 2 := by
  have hn := MathlibExt.Combinatorics.ScottishBook179Wanted.mul_choose_half_sq_le_four_pow j
  have hnr : (j : ℝ) * (j.choose (j / 2) : ℝ) ^ 2 ≤ (4 : ℝ) ^ j := by exact_mod_cast hn
  have hfrac : (j : ℝ) * middleLayerFraction j ^ 2 ≤ 1 := by
    rw [middleLayerFraction, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul,
      pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hnr
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
  rw [mul_pow, Real.sq_sqrt hμ]
  nlinarith only [hfrac, mul_nonneg (by linarith only [hj] : 0 ≤ 2 * (j : ℝ) - μ)
    (sq_nonneg (middleLayerFraction j))]

/-- Fix an integer weight at every member of `U` and a family of disjoint pairs in `U` with
unequal weights on each pair. For a uniform sample of size `0 < m < U.card`, the probability of
any given total weight times `√(F.card * pairSplitRate U.card m)` is at most `10`. The inequality
is written in counts, multiplied by the number of samples. -/
public theorem weight_atom_bound {V : Type*} [DecidableEq V] (U : Finset V) (F : Finset (Finset V))
    (w : V → ℤ) {m : ℕ} (hm : 0 < m) (hmn : m < U.card) (t : ℤ) (hU : ∀ D ∈ F, D ⊆ U)
    (hd : (F : Set (Finset V)).Pairwise Disjoint) (hw : ∀ D ∈ F, ∃ a b, D = {a, b} ∧ w a ≠ w b) :
    Real.sqrt (F.card * pairSplitRate U.card m) *
      (((U.powersetCard m).filter fun x => ∑ v ∈ x, w v = t).card : ℝ) ≤
        10 * (U.powersetCard m).card := by
  classical
  let S := U.powersetCard m
  let μ : ℝ := F.card * pairSplitRate U.card m
  let B := S.filter fun x => (splitCount F x : ℝ) < μ / 2
  let H := S.filter fun x => ∑ v ∈ x, w v = t
  change Real.sqrt μ * (H.card : ℝ) ≤ 10 * S.card
  have hH : H.card ≤ S.card := card_le_card (filter_subset _ _)
  by_cases hμ : μ ≤ 1
  · have hr : Real.sqrt μ ≤ 1 := by simpa using Real.sqrt_le_sqrt hμ
    calc
      _ ≤ 1 * (S.card : ℝ) := mul_le_mul hr (Nat.cast_le.mpr hH) (Nat.cast_nonneg _) (by norm_num)
      _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hμ1 : 1 ≤ μ := le_of_lt (lt_of_not_ge hμ)
  have hμ0 : 0 ≤ μ := by linarith
  have hrμ : Real.sqrt μ ≤ μ := by
    apply (Real.sqrt_le_iff.mpr ⟨hμ0, ?_⟩)
    nlinarith [mul_nonneg hμ0 (sub_nonneg.mpr hμ1)]
  have hpair (D : Finset V) (hD : D ∈ F) : D ⊆ U ∧ D.card = 2 := by
    obtain ⟨a, b, he, hne⟩ := hw D hD
    exact ⟨hU D hD, he ▸ card_pair (fun h => hne (congrArg w h))⟩
  have htail : (B.card : ℝ) * μ ≤ 8 * S.card := splitCount_lower_tail U F hm hmn hpair hd
  calc
    _ ≤ Real.sqrt μ * ∑ x ∈ S, middleLayerFraction (splitCount F x) :=
      mul_le_mul_of_nonneg_left (count_weight_le_sum_middle U F w m t hU hd hw) (Real.sqrt_nonneg _)
    _ = _ := mul_sum ..
    _ ≤ ∑ x ∈ S, (2 + if (splitCount F x : ℝ) < μ / 2 then μ else 0) := by
      apply sum_le_sum
      intro x _
      split
      · linarith only [mul_le_mul_of_nonneg_left (middle_le_one (splitCount F x))
          (Real.sqrt_nonneg μ), hrμ]
      · rename_i hlarge
        simpa only [add_zero] using scaled_middle_le hμ0 (le_of_not_gt hlarge)
    _ = (S.card : ℝ) * 2 + (B.card : ℝ) * μ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := by linarith only [htail]

/-- For integer weights of absolute value at most `k > 0` and a uniform `m`-subset of `U` with
`0 < m < U.card`, every atom times `√(q * (r - |s|) / (2k))` is at most `10`, where `q` is the
splitting rate, `r` the nonzero support size, and `s` the signed total. The left side vanishes
if `r ≤ |s|`. The inequality is multiplied by the sample-space size. -/
public theorem weight_atom_bound_of_signed_total {V : Type*} (U : Finset V)
    (w : V → ℤ) {m : ℕ} (hm : 0 < m) (hmn : m < U.card) {k : ℤ} (hk : 0 < k)
    (hw : ∀ v ∈ U, |w v| ≤ k) (t : ℤ) :
    let r : ℝ := (U.filter fun v => w v ≠ 0).card
    let s : ℤ := ∑ v ∈ U, w v
    Real.sqrt ((r - (|s| : ℤ)) / (2 * (k : ℝ)) * pairSplitRate U.card m) *
      (((U.powersetCard m).filter fun x => ∑ v ∈ x, w v = t).card : ℝ) ≤
        10 * (U.powersetCard m).card := by
  classical
  obtain ⟨F, hd, hF, hc⟩ := exists_unequal_pairs U w hw
  have hbound := weight_atom_bound U F w hm hmn t (fun D hD => (hF D hD).1) hd
    (fun D hD => (hF D hD).2)
  apply le_trans _ hbound
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  have hn : (1 : ℝ) < U.card := by exact_mod_cast (by omega : 1 < U.card)
  have hq : 0 ≤ pairSplitRate U.card m := by
    unfold pairSplitRate
    apply div_nonneg
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hmn.le))
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  apply mul_le_mul_of_nonneg_right _ hq
  apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
  rw [mul_comm (F.card : ℝ)]
  exact_mod_cast hc

end MathlibExt.GraphTheory.RamseyInducedSizes
