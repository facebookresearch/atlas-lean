/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleMinded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for single-minded critical-price mechanisms on two goods `0` and `1`. -/

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleMinded

open Set
open MathlibExt.GameTheory.MechanismDesign.SingleMinded

/-- A posted-threshold rule: the request `S` wins exactly at bids of at least `c S`. -/
private def thresholdRule (c : Finset (Fin 2) → ℝ) : Finset (Fin 2) → ℝ → Prop :=
  fun S b ↦ c S ≤ b

private theorem winSet_thresholdRule {c : Finset (Fin 2) → ℝ} {S : Finset (Fin 2)}
    (hc : 0 ≤ c S) : winSet (thresholdRule c) S = Ici (c S) := by
  ext b
  simp only [winSet, thresholdRule, mem_ofPred_eq, mem_Ici]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc.trans h, h⟩⟩

private theorem criticalPrice_thresholdRule {c : Finset (Fin 2) → ℝ} {S : Finset (Fin 2)}
    (hc : 0 ≤ c S) : criticalPrice (thresholdRule c) S = c S := by
  simp [criticalPrice, MathlibExt.GameTheory.MechanismDesign.CriticalBid.cutoff,
    winSet_thresholdRule hc]

private theorem utility_thresholdRule_win {c : Finset (Fin 2) → ℝ} {S T : Finset (Fin 2)}
    {v b : ℝ} (hc : 0 ≤ c S) (hb : c S ≤ b) :
    utility (thresholdRule c) T v S b = value T v S - c S := by
  have hm : b ∈ winSet (thresholdRule c) S := by
    rw [winSet_thresholdRule hc]
    exact hb
  rw [utility, allocation_of_mem hm, payment_of_mem hm, criticalPrice_thresholdRule hc]

private theorem bidMonotone_thresholdRule (c : Finset (Fin 2) → ℝ) :
    BidMonotone (thresholdRule c) :=
  fun _ _ _ _ h hbb' ↦ h.trans hbb'

/-! ### Prices in the wrong order: `3` for `{0}` and `1` for `{0, 1}` -/

/-- The nested prices are reversed: the larger request is cheaper. -/
private def reversed (S : Finset (Fin 2)) : ℝ := if S = {0, 1} then 1 else 3

private theorem reversed_nonneg (S : Finset (Fin 2)) : 0 ≤ reversed S := by
  unfold reversed
  split_ifs <;> norm_num

private theorem reversed_single : reversed {0} = 3 := by
  unfold reversed
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

private theorem reversed_pair : reversed {0, 1} = 1 := by
  simp [reversed]

/-- Each fixed request is a critical-price rule, so bid-only truthfulness holds. -/
example (S : Finset (Fin 2)) (v b : ℝ) :
    v * MathlibExt.GameTheory.MechanismDesign.CriticalBid.allocation
        (winSet (thresholdRule reversed) S) b -
      MathlibExt.GameTheory.MechanismDesign.CriticalBid.payment
        (winSet (thresholdRule reversed) S) b ≤
    v * MathlibExt.GameTheory.MechanismDesign.CriticalBid.allocation
        (winSet (thresholdRule reversed) S) v -
      MathlibExt.GameTheory.MechanismDesign.CriticalBid.payment
        (winSet (thresholdRule reversed) S) v :=
  MathlibExt.GameTheory.MechanismDesign.CriticalBid.truthful
    (isUpperSet_winSet (bidMonotone_thresholdRule reversed) S) (winSet_subset_Ici _ S) v b

/-- Truthful type `({0}, 5)` pays `3` and gets utility `2`. -/
example : utility (thresholdRule reversed) {0} 5 {0} 5 = 2 := by
  rw [utility_thresholdRule_win (reversed_nonneg _) (by norm_num [reversed_single, reversed_pair]),
    value_of_subset (Finset.Subset.refl _)]
  norm_num [reversed_single, reversed_pair]

/-- Enlarging the request to `{0, 1}` wins at price `1`: utility `4`. -/
example : utility (thresholdRule reversed) {0} 5 {0, 1} 5 = 4 := by
  rw [utility_thresholdRule_win (reversed_nonneg _) (by norm_num [reversed_single, reversed_pair]),
    value_of_subset (by decide)]
  norm_num [reversed_single, reversed_pair]

/-- The enlargement is profitable, so the rule is not truthful over requests. -/
theorem reversed_enlargement_profitable :
    utility (thresholdRule reversed) {0} 5 {0} 5 <
      utility (thresholdRule reversed) {0} 5 {0, 1} 5 := by
  rw [utility_thresholdRule_win (reversed_nonneg _) (by norm_num [reversed_single, reversed_pair]),
    utility_thresholdRule_win (reversed_nonneg _) (by norm_num [reversed_single, reversed_pair]),
    value_of_subset (Finset.Subset.refl _), value_of_subset (by decide)]
  norm_num [reversed_single, reversed_pair]

/-- Hence the reversed rule cannot be bundle monotone. -/
theorem not_bundleMonotone_reversed : ¬BundleMonotone (thresholdRule reversed) := fun h ↦
  (reversed_enlargement_profitable.trans_le
    (utility_le_truthful (bidMonotone_thresholdRule reversed) h ⟨0, by simp⟩ {0, 1} 5)).false

/-! ### A monotone rule: the price of a request is its size -/

private def bySize (S : Finset (Fin 2)) : ℝ := S.card

private theorem bySize_nonneg (S : Finset (Fin 2)) : 0 ≤ bySize S := Nat.cast_nonneg _

private theorem bundleMonotone_bySize : BundleMonotone (thresholdRule bySize) := by
  intro S S' b _ _ hsub h
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans h

/-- Theorem 9.6 applies: true type `({0, 1}, 5)` cannot gain from any report. -/
example (S : Finset (Fin 2)) (b : ℝ) :
    utility (thresholdRule bySize) {0, 1} 5 S b ≤ utility (thresholdRule bySize) {0, 1} 5 {0, 1} 5 :=
  utility_le_truthful (bidMonotone_thresholdRule bySize) bundleMonotone_bySize ⟨0, by simp⟩ S b

/-- Truthful utility of `({0, 1}, 5)`: value `5` minus price `2`. -/
example : utility (thresholdRule bySize) {0, 1} 5 {0, 1} 5 = 3 := by
  rw [utility_thresholdRule_win (bySize_nonneg _) (by norm_num [bySize]),
    value_of_subset (Finset.Subset.refl _)]
  norm_num [bySize]

/-- Reporting the subset `{0}` wins `{0}` at price `1` but has true gross value zero. -/
example : utility (thresholdRule bySize) {0, 1} 5 {0} 5 = -1 := by
  rw [utility_thresholdRule_win (bySize_nonneg _) (by norm_num [bySize]),
    value_of_not_subset (by decide)]
  norm_num [bySize]

/-- An incomparable report `{1}` for true request `{0}` also has gross value zero. -/
example : utility (thresholdRule bySize) {0} 5 {1} 5 = -1 := by
  rw [utility_thresholdRule_win (bySize_nonneg _) (by norm_num [bySize]),
    value_of_not_subset (by decide)]
  norm_num [bySize]

/-- Nested thresholds under bundle monotonicity: `{0}` costs at most `{0, 1}`. -/
example : criticalPrice (thresholdRule bySize) {0} ≤ criticalPrice (thresholdRule bySize) {0, 1} :=
  criticalPrice_le_criticalPrice bundleMonotone_bySize ⟨0, by simp⟩ (by decide)
    ⟨2, by rw [winSet_thresholdRule (bySize_nonneg _)]; norm_num [bySize]⟩

/-- A loser pays nothing and gets nothing. -/
example : utility (thresholdRule bySize) {0, 1} 5 {0, 1} 1 = 0 := by
  have hm : (1 : ℝ) ∉ winSet (thresholdRule bySize) {0, 1} := by
    rw [winSet_thresholdRule (bySize_nonneg _)]
    norm_num [bySize]
  rw [utility, allocation_of_notMem hm, payment_of_notMem hm, value_of_not_subset (by decide)]
  norm_num

section Boundaries

open MathlibExt.GameTheory.MechanismDesign in
/-- Without bid monotonicity, a bid above an attainable cutoff can lose. -/
example : let wins := fun (_ : Finset (Fin 1)) (b : ℝ) ↦ b = 1
    criticalPrice wins {0} = 1 ∧ (1 : ℝ) ∈ winSet wins {0} ∧ (2 : ℝ) ∉ winSet wins {0} := by
  dsimp only
  have h : winSet (fun _ b ↦ b = 1) ({0} : Finset (Fin 1)) = {1} := by
    ext b
    simp only [winSet, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨And.right, fun hb ↦ ⟨hb ▸ zero_le_one, hb⟩⟩
  simp [criticalPrice, CriticalBid.cutoff, h]

/-- A constant winning rule has both monotonicities. Charging the reported bid instead of
its critical price lets a bidder worth `2` gain by reporting `1` for the same singleton. -/
example : let wins := fun (_ : Finset (Fin 1)) (_ : ℝ) ↦ True
    let T : Finset (Fin 1) := {0}
    BidMonotone wins ∧ BundleMonotone wins ∧
      value T 2 (allocation wins T 2) - 2 < value T 2 (allocation wins T 1) - 1 := by
  dsimp only
  refine ⟨fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ ↦ trivial, ?_⟩
  norm_num [allocation, winSet, value]

open MathlibExt.GameTheory.MechanismDesign in
/-- For an empty true request, even the empty award has value `v`. With no winning reports,
truthful utility can differ from binary-service utility and can be negative at a signed value. -/
example : let loses := fun (_ : Finset (Fin 1)) (_ : ℝ) ↦ False
    utility loses ∅ 5 ∅ 5 = 5 ∧
      5 * CriticalBid.allocation (winSet loses ∅) 5 - CriticalBid.payment (winSet loses ∅) 5 = 0 ∧
      utility loses ∅ (-1) ∅ (-1) = -1 := by
  simp [utility, allocation, value, payment, CriticalBid.allocation, CriticalBid.payment, winSet]

/-- Free disposal need not hold for a negative value attached to a nonempty request. -/
example : value ({0} : Finset (Fin 1)) (-1) ∅ = 0 ∧
    value ({0} : Finset (Fin 1)) (-1) {0} = -1 := by
  simp [value]

end Boundaries

end MathlibExtTest.GameTheory.MechanismDesign.SingleMinded
