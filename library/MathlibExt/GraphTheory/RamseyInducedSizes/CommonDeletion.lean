/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SampleVariance
public import MathlibExt.GraphTheory.RamseyInducedSizes.ExceptionalCounts
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Choosing one deletion for many switching indices

Per-index success probability does not give one deletion favorable at every index. Counting the
failed indices instead retains a positive proportion while simultaneously controlling the total
absolute deviation of the switch increments on that same deletion.

Source: [M. Kwan and B. Sudakov, *Proof of a conjecture on induced subgraphs of Ramsey graphs*
(§4, Claim 4.5)][kwanSudakov2019Induced].
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- On a uniform `m`-subset of `U`, `0 < m < U.card`, weights bounded in absolute value by
`b ≥ 0` give a mean absolute deviation of the total at most `b √m`. -/
public theorem sample_abs_mean {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ v ∈ U, |w v| ≤ b) :
    let μ := (m : ℝ) / U.card * ∑ v ∈ U, w v
    (∑ D ∈ U.powersetCard m, |(∑ v ∈ D, w v) - μ|) ≤
      (U.powersetCard m).card * (b * Real.sqrt m) := by
  intro μ
  let S := U.powersetCard m
  let f (D : Finset V) := (∑ v ∈ D, w v) - μ
  change (∑ D ∈ S, |f D|) ≤ (S.card : ℝ) * (b * Real.sqrt m)
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun D => |f D|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  have hv : (∑ D ∈ S, f D ^ 2) ≤ S.card * (m * b ^ 2) := sample_variance_le U w hm hmn hw
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  apply (h.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))).trans_eq
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- If at least `1/4` of `m`-subsets of `U` are successful separately for each index in `J`,
there is a single subset successful on at least `J.card / 10` indices. For the same sample,
the sum of absolute centered weight sums over a second family `I` of bounded weights is at
most `12 I.card b √m`, for `b > 0` and `0 < m < U.card`. -/
public theorem exists_common_deletion {V ι κ : Type*} (U : Finset V) (I : Finset ι) (J : Finset κ)
    (w : ι → V → ℝ) (ok : Finset V → κ → Prop) [DecidableRel ok] {b : ℝ} (hb : 0 < b) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) (hw : ∀ i ∈ I, ∀ v ∈ U, |w i v| ≤ b)
    (hgood : ∀ j ∈ J, (U.powersetCard m).card ≤ 4 * ((U.powersetCard m).filter (ok · j)).card) :
    ∃ D ∈ U.powersetCard m, J.card ≤ 10 * (J.filter (ok D)).card ∧
      (∑ i ∈ I, |(∑ v ∈ D, w i v) - (m : ℝ) / U.card * ∑ v ∈ U, w i v|) ≤
        12 * I.card * b * Real.sqrt m := by
  classical
  let S := U.powersetCard m
  let cost (D : Finset V) := ∑ i ∈ I, |(∑ v ∈ D, w i v) - (m : ℝ) / U.card * ∑ v ∈ U, w i v|
  let L := (I.card : ℝ) * (b * Real.sqrt m)
  let B := S.filter fun D => 12 * L < cost D
  have hS : 0 < S.card := by dsimp only [S]; rw [card_powersetCard]; exact Nat.choose_pos hmn.le
  have hmass : 12 * B.card ≤ S.card := by
    obtain rfl | hi := I.eq_empty_or_nonempty
    · simp [B,L,cost]
    have hI : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
    have hL : 0 < L := by dsimp only [L]; positivity
    have hmean : (∑ D ∈ S, cost D) ≤ S.card * L := by
      dsimp only [cost]
      rw [sum_comm]
      apply le_trans (sum_le_sum fun i hi => sample_abs_mean U (w i) hm hmn hb.le (hw i hi))
      simp only [L,S,card_powersetCard,sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h := (count_large_mul_le S cost (fun D _ => sum_nonneg (fun _ _ => abs_nonneg _))
      (12 * L)).trans hmean
    change (B.card : ℝ) * (12 * L) ≤ _ at h
    have hc : (12 * (B.card : ℝ)) * L ≤ S.card * L := by linarith only [h]
    exact_mod_cast (le_of_mul_le_mul_right hc hL)
  let fail D j := ¬ok D j
  let A := S.filter fun D => (9/10 : ℝ) * J.card < ((J.filter (fail D)).card : ℝ)
  have hfj (j : κ) (hj : j ∈ J) : ((S.filter (fail · j)).card : ℝ) ≤ S.card * (3/4) := by
    have hc := card_filter_add_card_filter_not (s := S) (ok · j)
    have hg := hgood j hj
    change S.card ≤ 4 * (S.filter (ok · j)).card at hg
    have hle : 4 * (S.filter (fail · j)).card ≤ 3 * S.card := by dsimp only [fail]; omega
    linarith only [(show 4 * ((S.filter (fail · j)).card : ℝ) ≤ 3 * S.card by exact_mod_cast hle)]
  have h := count_many_flags S J fail (h := 9/10) (show (0 : ℝ) ≤ 3/4 by norm_num) hfj
  change (A.card : ℝ) * (9/10) ≤ _ at h
  have hA : 6 * A.card ≤ 5 * S.card := by
    exact_mod_cast (by linarith only [h] : 6 * (A.card : ℝ) ≤ 5 * S.card)
  have hAB := card_union_le A B
  obtain ⟨D, hD, hout⟩ := exists_mem_notMem_of_card_lt_card (by omega : (A ∪ B).card < S.card)
  have hcost : cost D ≤ 12*L := le_of_not_gt fun h =>
    hout (mem_union_right _ (mem_filter.mpr ⟨hD,h⟩))
  have hJ : ((J.filter (fail D)).card : ℝ) ≤ (9/10 : ℝ) * J.card := le_of_not_gt fun h =>
    hout (mem_union_left _ (mem_filter.mpr ⟨hD,h⟩))
  have he := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := J) (ok D))
  change (((J.filter (ok D)).card + (J.filter (fail D)).card : ℕ) : ℝ) = _ at he
  rw [Nat.cast_add] at he
  have hkeep : (J.card : ℝ) ≤ 10 * (J.filter (ok D)).card := by linarith only [hJ, he]
  refine ⟨D,hD,by exact_mod_cast hkeep, ?_⟩
  change cost D ≤ _
  apply hcost.trans_eq
  dsimp only [L]
  ring

end MathlibExt.GraphTheory.RamseyInducedSizes
