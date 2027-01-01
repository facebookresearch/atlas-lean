/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.PrefixCounts
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Charging the serial suffix

On each chain only the markers and the last job are charged in the reference schedule.
The terminal date cancels the sum of the marker offsets. This calculation uses only
natural numbers, with the subtraction justified before cancellation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open Finset

namespace Shop

variable (d : Shop)

/-- Charge for rank `i` (starting at zero). The first `k` ranks are free. -/
def price (i : ℕ) :=
  if i < d.k then 0 else d.fixedCost + (d.m + 1) * (i - d.k) * d.len

/-- For `k ≤ n`, summing the rank charges gives the budget by
`Finset.sum_range_id`. -/
theorem sum_price (hk : d.k ≤ d.n) :
    ∑ i ∈ range d.n, d.price i = d.budget := by
  have hz : ∑ i ∈ range d.k, d.price i = 0 :=
    sum_eq_zero fun i hi => by simp [price, mem_range.mp hi]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hk]
  rw [sum_range_add, hz, zero_add]
  simp only [price, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left,
    sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_mul]
  rw [← mul_sum _ (fun i => i), sum_range_id]
  rfl

private def score (v : Fin d.n) (f : ℕ → ℕ) :=
  (∑ r ∈ range d.m, (f (d.mark v r) + 1 - d.limit r)) +
    (f (d.len - 1) + 1 - (d.k * d.len + d.degree v))

private theorem score_sum (s : d.Starts) (v : Fin d.n) :
    d.score v (s v) =
      ∑ j ∈ insert (d.len - 1) ((range d.m).image (d.mark v)), (s v j + 1 - d.date v j) := by
  have hn : d.len - 1 ∉ (range d.m).image (d.mark v) := by
    rintro h
    obtain ⟨r, hr, e⟩ := mem_image.mp h
    exact (d.mark_lt v (mem_range.mp hr)).ne e
  have hinj : Function.Injective (d.mark v) :=
    Function.LeftInverse.injective (g := fun j => (j - d.pad) / 2) (d.mark_div v)
  rw [sum_insert hn, sum_image hinj.injOn, date_last, add_comm]
  exact congrArg (· + _) (sum_congr rfl fun r hr => by rw [date_mark _ _ (mem_range.mp hr)])

private theorem score_subset (v : Fin d.n) :
    insert (d.len - 1) ((range d.m).image (d.mark v)) ⊆ range d.len := by
  intro j hj
  rw [mem_range]
  have := d.len_pos
  rcases mem_insert.mp hj with rfl | hj
  · omega
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
  exact (d.mark_lt v (mem_range.mp hr)).trans_le (Nat.sub_le ..)

private theorem score_eq (s : d.Starts) (v : Fin d.n)
    (h : ∀ j < d.len, s v j < d.n * d.len) : d.score v (s v) = d.cost s v := by
  rw [score_sum]
  apply sum_subset (d.score_subset v)
  intro j hj hn
  simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and] at hn
  have hj' := mem_range.mp hj
  rw [d.date_other v j (by omega) (fun r hr => Ne.symm (hn.2 r hr))]
  exact Nat.sub_eq_zero_of_le (h j hj')

private theorem serial_marker (v : Fin d.n) (a r : ℕ) (hr : r < d.m) :
    (d.k + a) * d.len + d.mark v r + 1 - d.limit r =
      a * d.len + d.pad + 2 * r + 2 * d.k * (d.m - r) + d.weight v r := by
  apply Nat.sub_eq_of_eq_add
  unfold mark limit
  have he : d.len = d.pad + 2 * r + 1 + 2 * (d.m - r) := by unfold len span; omega
  rw [he]
  ring

private theorem serial_score (v : Fin d.n) (i : ℕ) (hi : d.k ≤ i) :
    d.score v (fun j => i * d.len + j) = d.price i := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hdeg : d.degree v ≤ d.len := (d.degree_le v).trans (by unfold len span; omega)
  have ht : (d.k + a) * d.len + (d.len - 1) + 1 - (d.k * d.len + d.degree v) +
      d.degree v = a * d.len + d.len := by
    rw [Nat.add_mul]
    have := d.len_pos
    omega
  have hs : (∑ r ∈ range d.m, (d.m - r)) = d.m * d.m - d.m * (d.m - 1) / 2 := by
    rw [sum_tsub_distrib _ (fun r hr => (mem_range.mp hr).le), sum_const, card_range,
      smul_eq_mul, sum_range_id]
  unfold score
  rw [sum_congr rfl (fun r hr => d.serial_marker v a r (mem_range.mp hr))]
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, hs,
    price, ite_eq_right (not_lt_of_ge hi), Nat.add_sub_cancel_left, fixedCost]
  rw [← mul_sum _ (fun r => r) 2, sum_range_id]
  rw [add_assoc, add_comm (∑ r ∈ range d.m, d.weight v r), ← degree, ht]
  ring

variable {d} {s : d.Starts}

/-- If the start function on a chain is `j ↦ i * len + j` for every natural `j`
and `k ≤ i < n`, the chain has the assigned price independently of its vertex. -/
theorem serial_cost (v : Fin d.n) {i : ℕ} (hi : d.k ≤ i) (hin : i < d.n)
    (h : ∀ j, s v j = i * d.len + j) : d.cost s v = d.price i := by
  rw [← d.score_eq s v, funext h, d.serial_score v i hi]
  intro j hj
  rw [h]
  have := Nat.mul_le_mul_right d.len hin
  rw [Nat.succ_mul] at this
  omega

/-- A chain costs zero if all jobs finish by `n * len`, the markers meet their
dates, and the terminal finishes by `k * len`. -/
theorem free_cost (v : Fin d.n) (h : ∀ j < d.len, s v j < d.n * d.len)
    (hm : ∀ r < d.m, s v (d.mark v r) < d.limit r)
    (hl : s v (d.len - 1) < d.k * d.len) : d.cost s v = 0 := by
  rw [← d.score_eq s v h, score, sum_eq_zero (fun r hr =>
    Nat.sub_eq_zero_of_le (hm r (mem_range.mp hr))), zero_add]
  omega

/-- At rank `i ≥ k`, if no marker starts more than `loss` early and the last job
is at least `extra` late relative to its serial start after adding `loss`, the charge
plus `extra` is covered by the cost and one allowance of `loss` per scored job. -/
theorem price_le_cost (v : Fin d.n) {i loss extra : ℕ} (hi : d.k ≤ i)
    (hm : ∀ r < d.m, i * d.len + d.mark v r ≤ s v (d.mark v r) + loss)
    (hl : i * d.len + d.len + extra ≤ s v (d.len - 1) + 1 + loss) :
    d.price i + extra ≤ d.cost s v + (d.m + 1) * loss := by
  have lower : d.score v (s v) ≤ d.cost s v := by
    rw [score_sum]
    exact sum_le_sum_of_subset (d.score_subset v)
  have hm' := sum_le_sum (s := range d.m) (f := fun r =>
    i * d.len + d.mark v r + 1 - d.limit r) (g := fun r =>
    (s v (d.mark v r) + 1 - d.limit r) + loss) (fun r hr => by
      have := hm r (mem_range.mp hr)
      omega)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hm'
  have hd := d.degree_le v
  have hlen : d.m < d.len := by unfold len span; omega
  have := Nat.mul_le_mul_right d.len hi
  rw [← d.serial_score v i hi, Nat.succ_mul]
  unfold score at lower ⊢
  dsimp only
  omega

end Shop

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
