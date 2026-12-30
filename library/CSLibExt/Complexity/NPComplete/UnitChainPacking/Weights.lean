/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Midpoints
import Mathlib.Tactic.Linarith

/-!
# Weights for item and guard chains

For `P` cuts and any baseline `W`, every weight is at least `W - deviation P`.
If `W > deviation P`, as for `baseline P U L`, all weights are positive and
the following transfers are exact. For a positive-length item whose first slot
is at most its last, the surcharge is the penalty times the endpoint distance.
For the first `S` guard jobs, suppose both jobs at each mark `i < P` lie in
this prefix and their slots increase strictly across the mark. The discount
is the sum of the slot differences weighted by their prizes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

/-- Penalty per extra item slot with `P` cuts, greater than the total reward for ordered
pauses in `[0,P)`. -/
def penalty (P : ℕ) := P * prize P P + 1

/-- For `P` cuts, a bound on how far a guard or item weight can fall below its
baseline `W`, as shown by `guardWeight_lower` and `itemWeight_lower`. -/
def deviation (P : ℕ) := penalty P + 2 * budget P P

/-- Baseline for `P` cuts, full unweighted cost `U`, and sum of minimal item spans `L`. -/
def baseline (P U L : ℕ) := deviation P * (U + 1) + penalty P * L + 1

/-- Slot cost threshold for `P` cuts, full cost `U` and total minimal span `L`. -/
def threshold (P U L : ℕ) :=
  baseline P U L * U + penalty P * L - 2 * budget P P

/-- Zero-based guard job immediately before cut `i`, for bin length `B`. -/
def mark (B i : ℕ) := (i + 1) * (B - 2)

/-- Weight transferred from position `k+1` to `k` in the guard for `P` cuts
and bin length `B`. -/
def transfer (P B k : ℕ) :=
  ∑ i ∈ range P, if mark B i = k then prize P i else 0

/-- Guard weight at position `k` for baseline `W`, `P` cuts and bin length `B`. -/
def guardWeight (P B W k : ℕ) :=
  W + transfer P B k - (∑ i ∈ range P, if mark B i + 1 = k then prize P i else 0)

/-- Item weight at position `k` for length `a`, baseline `W`, and `P` cuts. -/
def itemWeight (P W a k : ℕ) :=
  W + (if k + 1 = a then penalty P else 0) - (if k = 0 then penalty P else 0)

variable {P B U L W : ℕ}

/-- The reward of any ordered family of `P` pauses within `P` slots is below
the penalty for even one interruption. -/
theorem Pauses.reward_lt {u v : ℕ → ℕ} (h : Pauses P u v) :
    ∑ i ∈ range P, (v i - u i) * prize P i < penalty P := by
  have ht : ∑ i ∈ range P, (v i - u i) ≤ P := h.total_le monotone_id
  unfold penalty
  apply Nat.lt_succ_of_le
  refine le_trans ?_ (Nat.mul_le_mul_right _ ht)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  unfold prize
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.succ_le_succ (mem_range.mp hi).le) _) _

/-- For all `P`, `U`, and `L`, the baseline exceeds the bound on a weight decrease. -/
theorem deviation_lt_baseline (P U L : ℕ) : deviation P < baseline P U L := by
  unfold baseline
  rw [Nat.mul_succ]
  omega

/-- For positive full cost, the subtraction of twice the guard budget is exact. -/
theorem threshold_add (hu : 0 < U) (P L : ℕ) :
    threshold P U L + 2 * budget P P = baseline P U L * U + penalty P * L := by
  apply Nat.sub_add_cancel
  have h := deviation_lt_baseline P U L
  unfold deviation at h
  have : baseline P U L ≤ baseline P U L * U := Nat.le_mul_of_pos_right _ hu
  omega

/-- A single unweighted unit above `U` exceeds the threshold even if every weight
is set to the baseline minus `deviation P`. -/
theorem baseline_dominates (P U L : ℕ) :
    threshold P U L < (baseline P U L - deviation P) * (U + 1) := by
  unfold threshold
  rw [Nat.sub_mul, Nat.mul_succ (baseline P U L)]
  have hb : baseline P U L = deviation P * (U + 1) + penalty P * L + 1 := rfl
  omega

/-- The outgoing guard transfer at any position costs at most the total budget.
Apply `Finset.sum_filter` and `Finset.sum_le_sum_of_subset` to `Finset.filter_subset`. -/
theorem outgoing_le (P B k : ℕ) :
    (∑ i ∈ range P, if mark B i + 1 = k then prize P i else 0) ≤ budget P P := by
  unfold budget
  rw [← sum_filter]
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- For any bin length `B` and position `k`, the guard weight is at least `W - deviation P`. -/
theorem guardWeight_lower (P B W k : ℕ) : W - deviation P ≤ guardWeight P B W k := by
  have := outgoing_le P B k
  unfold guardWeight deviation
  omega

/-- For any length `a` and position `k`, the item weight is at least `W - deviation P`. -/
theorem itemWeight_lower (P W a k : ℕ) : W - deviation P ≤ itemWeight P W a k := by
  unfold itemWeight deviation
  split_ifs <;> omega

/-- Expand the weighted cost of the first `S` guard jobs with slots `g` when the
baseline exceeds the deviation, all transfers are internal, and slot numbers
increase at every mark. The last term on the left is the total discount. -/
theorem guard_cost {S : ℕ} (g : ℕ → ℕ) (hw : deviation P < W)
    (hm : ∀ i < P, mark B i + 1 < S)
    (hg : ∀ i < P, g (mark B i) < g (mark B i + 1)) :
    (∑ k ∈ range S, guardWeight P B W k * (g k + 1)) +
      (∑ i ∈ range P, (g (mark B i + 1) - g (mark B i)) * prize P i) =
      W * ∑ k ∈ range S, (g k + 1) := by
  let loss k := ∑ i ∈ range P, if mark B i + 1 = k then prize P i else 0
  have ha : (∑ k ∈ range S, guardWeight P B W k * (g k + 1)) +
      (∑ k ∈ range S, loss k * (g k + 1)) =
      W * (∑ k ∈ range S, (g k + 1)) + ∑ k ∈ range S, transfer P B k * (g k + 1) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [← add_mul, ← add_mul]
    have hle : loss k ≤ W + transfer P B k := by
      have hl : loss k ≤ budget P P := outgoing_le _ _ _
      unfold deviation at hw
      omega
    exact congrArg (· * (g k + 1)) (Nat.sub_add_cancel hle)
  have hd : (∑ k ∈ range S, loss k * (g k + 1)) =
      (∑ k ∈ range S, transfer P B k * (g k + 1)) +
      ∑ i ∈ range P, (g (mark B i + 1) - g (mark B i)) * prize P i := by
    unfold loss transfer
    simp_rw [sum_mul, ite_mul, zero_mul]
    rw [sum_comm, sum_comm (s := range S), ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h := hm i (mem_range.mp hi)
    rw [sum_ite_eq_of_mem _ _ (fun k => prize P i * (g k + 1)) (mem_range.mpr h),
      sum_ite_eq_of_mem _ _ (fun k => prize P i * (g k + 1)) (mem_range.mpr (by omega)),
      mul_comm _ (prize P i), ← mul_add]
    have := hg i (mem_range.mp hi)
    congr 1
    omega
  omega

/-- For a positive item length `a`, slots `x` ordered at the endpoints and baseline
above the deviation, the extra cost is the penalty times the endpoint distance. -/
theorem item_cost {a : ℕ} (x : ℕ → ℕ) (hw : deviation P < W) (ha : 0 < a)
    (hx : x 0 ≤ x (a - 1)) :
    (∑ k ∈ range a, itemWeight P W a k * (x k + 1)) =
      W * (∑ k ∈ range a, (x k + 1)) + penalty P * (x (a - 1) - x 0) := by
  have he : (∑ k ∈ range a, itemWeight P W a k * (x k + 1)) +
      (∑ k ∈ range a, if 0 = k then penalty P * (x k + 1) else 0) =
      W * (∑ k ∈ range a, (x k + 1)) +
        ∑ k ∈ range a, if a - 1 = k then penalty P * (x k + 1) else 0 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold itemWeight deviation at *
    have hp : penalty P ≤ W := by omega
    have := Nat.mul_le_mul_right (x k + 1) hp
    split_ifs <;> simp only [Nat.sub_mul, add_mul] <;> omega
  rw [sum_ite_eq_of_mem _ _ (fun k => penalty P * (x k + 1)) (mem_range.mpr ha),
    sum_ite_eq_of_mem _ _ (fun k => penalty P * (x k + 1)) (mem_range.mpr (by omega))] at he
  apply Nat.add_right_cancel (m := penalty P * (x 0 + 1))
  rw [he, add_assoc, ← mul_add, show x (a - 1) - x 0 + (x 0 + 1) = x (a - 1) + 1 by omega]

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
