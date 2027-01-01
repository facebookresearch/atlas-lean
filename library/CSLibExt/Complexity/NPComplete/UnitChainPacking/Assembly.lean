/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Packing
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Timeline
import Mathlib.Algebra.BigOperators.Fin

/-!
# Building a full slot schedule from a packing

Suppose a finite family of items is assigned to `P+1` bins, each with total
length `B ≥ 3`. There exist start slots for the contiguous items such that,
together with the forward guard, they count each slot below the horizon twice.
The same starts work for every baseline `W` and every slot function `f`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

variable {α : Type*} [Fintype α] {a : α → ℕ} {P B U L W : ℕ}

omit [Fintype α] in
/-- Items in a finite set admit contiguous starts forming one interval of their
total length from `t`, with each slot counted exactly once. -/
theorem concatenate (a : α → ℕ) (s : Finset α) (t : ℕ) :
    ∃ r : α → ℕ, ∀ f : ℕ → ℕ, (∑ j ∈ s, ∑ k ∈ range (a j), f (r j + k)) =
      ∑ k ∈ range (∑ j ∈ s, a j), f (t + k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => t, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨fun i => if i = j then t + ∑ z ∈ s, a z else r i, fun f => ?_⟩
    rw [sum_insert hj, sum_insert hj, add_comm (a j), sum_range_add]
    have he (i : α) (hi : i ∈ s) : i ≠ j := by rintro rfl; contradiction
    rw [add_comm, ← hr f]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [he i hi]
    · simp [add_assoc]

/-- If the assignment to `P+1` bins has common subtotal `B ≥ 3`, the items have
contiguous starts giving full occupancy with the guard for any baseline `W`. -/
theorem assemble (hb : 3 ≤ B) (bin : α → Fin (P + 1))
    (hs : ∀ i, ∑ j ∈ univ.filter (fun j => bin j = i), a j = B) :
    ∃ r : α → ℕ, ∀ (W : ℕ) (f : ℕ → ℕ),
      tally P B W a (guardSlot P B) (fun j k => r j + k) (fun _ => f) =
        2 * ∑ t ∈ range (horizon P B), f t := by
  choose r hr using fun i : Fin (P + 1) =>
    concatenate a (univ.filter fun j => bin j = i) (i.val * (B - 1))
  refine ⟨fun j => r (bin j) j, fun W f => ?_⟩
  unfold tally
  rw [← timeline P hb f]
  congr 1
  rw [← sum_fiberwise univ bin, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ k ∈ range B, f (i * (B - 1) + k))]
  apply sum_congr rfl
  intro i _
  have he := hr i f
  rw [hs i] at he
  rw [← he]
  exact sum_congr rfl fun j hj => by simp only [(mem_filter.mp hj).2]

/-- For `B ≥ 3`, positive item lengths scheduled contiguously with the forward guard
and full two-place occupancy meet the threshold for total minimal span `L` and
full unweighted cost `U`. -/
theorem assembled_cost (hb : 3 ≤ B) (ha : ∀ j, 0 < a j) {r : α → ℕ}
    (hU : U = fullCost 2 (horizon P B)) (hL : L = ∑ j, (a j - 1))
    (hf : ∀ f : ℕ → ℕ,
      tally P B (baseline P U L) a (guardSlot P B) (fun j k => r j + k) (fun _ => f) =
        2 * ∑ t ∈ range (horizon P B), f t) :
    tally P B (baseline P U L) a (guardSlot P B) (fun j k => r j + k)
      (fun w t => w * (t + 1)) ≤ threshold P U L := by
  have hx (j : α) : Steps (a j) (fun k => r j + k) := fun k _ => Nat.lt_succ_self _
  have hu : 0 < U := by
    rw [hU, fullCost]
    exact Nat.mul_pos (by decide) (sum_pos (fun _ _ => Nat.succ_pos _)
      ⟨0, mem_range.mpr (by unfold horizon guardSize; omega)⟩)
  have hc := (hf (fun t => t + 1)).trans hU.symm
  apply (cost_iff (guardSlot_steps P B) hx ha hu L hc).mpr
  simp [guardSlot_reward P hb, hL]

/-- A flat job family counted exactly twice at each slot below `T` and nowhere
else (by sums against arbitrary natural-valued functions) fits in two places. -/
theorem fits_of_full {u : α → ℕ} {T : ℕ}
    (hf : ∀ f : ℕ → ℕ, (∑ j, f (u j)) = 2 * ∑ t ∈ range T, f t) : Fits 2 u := by
  intro t
  have h := hf (fun k => if k = t then 1 else 0)
  rw [sum_ite_eq' _ _ (fun _ => 1), sum_boole, Nat.cast_id] at h
  rw [h]
  split <;> decide

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
