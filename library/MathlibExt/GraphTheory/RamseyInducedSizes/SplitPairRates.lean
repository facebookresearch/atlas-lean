/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SplitPairCounts
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequencies of split pairs in samples of prescribed size

Selecting exactly one endpoint changes the outside sample from `m` of `n` to `m - 1` of `n - 2`.
The resulting change in the splitting probability of a second pair is bounded uniformly in `m`.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- For `2 ≤ n` and `m ≤ n`, the fraction of `m`-subsets of an `n`-set that contain exactly one
of two specified elements. -/
@[expose] public noncomputable def pairSplitRate (n m : ℕ) : ℝ :=
  2 * m * ((n : ℝ) - m) / (n * ((n : ℝ) - 1))

private theorem choose_skip_two {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (n - 2).choose (m - 1) * n * (n - 1) = n.choose m * m * (n - m) := by
  have hkeep : n.choose m * m = n * (n - 1).choose (m - 1) := by
    simpa only [Nat.choose_one_right] using Nat.choose_mul (n := n) hm
  have hskip := Nat.choose_mul_succ_eq (n - 2) (m - 1)
  rw [show n - 2 + 1 = n - 1 by omega, show n - 1 - (m - 1) = n - m by omega] at hskip
  rw [hkeep]
  calc
    _ = n * ((n - 2).choose (m - 1) * (n - 1)) := by ring
    _ = n * ((n - 1).choose (m - 1) * (n - m)) := congrArg (n * ·) hskip
    _ = _ := (Nat.mul_assoc ..).symm

/-- For a pair `D ⊆ U` and `m ≤ U.card`, exactly the fraction `pairSplitRate U.card m` of the
size-`m` samples contains one element of `D`. -/
public theorem one_split_count_eq_rate {α : Type*} [DecidableEq α] (U D : Finset α) {m : ℕ}
    (hD : D ⊆ U) (hd : D.card = 2) (hm : m ≤ U.card) :
    (((U.powersetCard m).filter fun x => (x ∩ D).card = 1).card : ℝ) =
      ((U.powersetCard m).card : ℝ) * pairSplitRate U.card m := by
  obtain rfl | hm0 := Nat.eq_zero_or_pos m
  · simp [pairSplitRate]
  have hn : 2 ≤ U.card := hd ▸ card_le_card hD
  have hz : (U.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : U.card ≠ 0)
  have hr : (2 : ℝ) ≤ U.card := by exact_mod_cast hn
  have ho : (U.card : ℝ) - 1 ≠ 0 := by linarith
  have he := congrArg (Nat.cast : ℕ → ℝ) (choose_skip_two hn hm0 hm)
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ U.card), Nat.cast_sub hm,
    Nat.cast_one] at he
  rw [card_one_split U D hD hd hm0, card_powersetCard, pairSplitRate]
  push_cast
  field_simp [hz, ho]
  linarith

/-- For two disjoint two-element blocks inside `U`, the fraction of `m`-subsets splitting both
is the splitting rate times the rate on the population outside one pair (`0 < m < U.card`). -/
public theorem two_split_count_eq_rate {α : Type*} [DecidableEq α] (U D E : Finset α) {m : ℕ}
    (hD : D ⊆ U) (hd : D.card = 2) (hE : E ⊆ U) (he : E.card = 2) (hDE : Disjoint D E)
    (hm : 0 < m) (hmn : m < U.card) :
    (((U.powersetCard m).filter fun x => (x ∩ D).card = 1 ∧ (x ∩ E).card = 1).card : ℝ) =
      (U.powersetCard m).card * pairSplitRate U.card m *
        pairSplitRate (U.card - 2) (m - 1) := by
  have hEU : E ⊆ U \ D := fun a ha => mem_sdiff.mpr ⟨hE ha, disjoint_left.mp hDE.symm ha⟩
  have hsize : (U \ D).card = U.card - 2 := by rw [card_sdiff_of_subset hD, hd]
  have hm' : m - 1 ≤ (U \ D).card := by rw [hsize]; omega
  have h1 := one_split_count_eq_rate U D hD hd hmn.le
  rw [card_one_split U D hD hd hm, Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 := one_split_count_eq_rate (U \ D) E hEU he hm'
  rw [card_powersetCard, hsize] at h2
  rw [card_two_splits U D E hD hd hDE hm, Nat.cast_mul, Nat.cast_ofNat, h2, ← mul_assoc, h1]

private theorem rate_step_real {n m : ℝ} (hn : 4 ≤ n) :
    2 * (m - 1) * (n - m - 1) / ((n - 2) * (n - 3)) ≤
      2 * m * (n - m) / (n * (n - 1)) + 1 / ((n - 1) * (n - 3)) := by
  have h0 : 0 < n := by linarith
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n - 2 := by linarith
  have h3 : 0 < n - 3 := by linarith
  have hpos := mul_pos (mul_pos (mul_pos h0 h1) h2) h3
  have hnum : 0 ≤ (2 * n - 3) * (2 * m - n) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hid : 2 * (m - 1) * (n - m - 1) / ((n - 2) * (n - 3)) -
      2 * m * (n - m) / (n * (n - 1)) - 1 / ((n - 1) * (n - 3)) =
      -((2 * n - 3) * (2 * m - n) ^ 2) / (n * (n - 1) * (n - 2) * (n - 3)) := by
    field_simp
    ring
  linarith only [hid, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hpos.le]

/-- After splitting one pair, the splitting probability for a disjoint second pair increases
by at most `1 / (n - 1)` whenever `n ≥ 4` and `m ≥ 1`. -/
public theorem pairSplitRate_after_le {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) :
    pairSplitRate (n - 2) (m - 1) ≤ pairSplitRate n m + 1 / ((n : ℝ) - 1) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold pairSplitRate
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat,
    show (n : ℝ) - 2 - (m - 1) = n - m - 1 by ring,
    show (n : ℝ) - 2 - 1 = n - 3 by ring]
  apply (rate_step_real hn').trans
  apply add_le_add le_rfl
  apply one_div_le_one_div_of_le (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 1) (by linarith : 0 ≤ (n : ℝ) - 4)]

end MathlibExt.GraphTheory.RamseyInducedSizes
