/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Cost
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Pauses
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The cuts of a full schedule

Suppose the guard slots increase strictly below the horizon. In every prefix of
`t` slots through the horizon, guard jobs and processed item units total `2*t`.
The items form a finite family of contiguous chains longer than `P`. Their lengths
and the bin length `B ≥ 3` have a common divisor `M > 2*P`.

At each nonempty marked pause `i < P`, the displacements before and after the
pause sum to `2*i+1`, and the items finished by the exit have total length
`(i+1)*B`. If the guard reward reaches or exceeds the budget, this subtotal
holds at every cut `i < P`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

variable {α : Type*} [Fintype α] {a s : α → ℕ} {x : α → ℕ → ℕ}
  {g : ℕ → ℕ} {P B M W S T k : ℕ}

/-- A contiguous chain of length `n` starting at `s` processes `min n (t-s)` units before `t`.
Use `Finset.sum_boole` and `Finset.Iio_filter_lt` to count the eligible indices via
`Nat.Iio_eq_range` and `Nat.card_Iio`. -/
theorem prefix_count (n s t : ℕ) :
    (∑ j ∈ range n, if s + j < t then 1 else 0) = min n (t - s) := by
  simp_rw [← Nat.lt_sub_iff_add_lt']
  rw [sum_boole, Nat.cast_id, ← Nat.Iio_eq_range, Iio_filter_lt, Nat.card_Iio]

/-- The increase of processed work at a slot equals the number of active items. -/
theorem processed_succ (a s : α → ℕ) (t : ℕ) :
    processed a s (t + 1) = processed a s t + (active a s t).card := by
  unfold processed active
  rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> omega

/-- A prefix of length `t ≤ horizon P B` in a fully occupied schedule contains
`2*t` units, split between guard jobs and the contiguous items. -/
theorem prefix_work (hc : ∀ j k, k < a j → x j k = s j + k)
    (hf : ∀ f : ℕ → ℕ, tally P B W a g x (fun _ => f) =
      2 * ∑ t ∈ range (horizon P B), f t)
    (t : ℕ) (ht : t ≤ horizon P B) :
    (∑ k ∈ range (guardSize P B), if g k < t then 1 else 0) + processed a s t = 2 * t := by
  have he := hf (fun y => if y < t then 1 else 0)
  have hr := prefix_count (horizon P B) 0 t
  simp only [zero_add, Nat.sub_zero, min_eq_right ht] at hr
  unfold tally at he
  rw [hr] at he
  rw [← he]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← prefix_count]
  exact sum_congr rfl fun k hk => by rw [hc j k (mem_range.mp hk)]

private theorem guard_count (hg : Steps S g) {t : ℕ} (hk : k ≤ S)
    (hl : ∀ i < k, g i < t) (hr : k < S → t ≤ g k) :
    (∑ j ∈ range S, if g j < t then 1 else 0) = k := by
  rw [sum_boole, Nat.cast_id]
  have he : (range S).filter (fun j => g j < t) = range k := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, ht⟩
      by_contra! he
      have := hg.distance he hj
      have := hr (by omega)
      omega
    · exact fun hj => ⟨by omega, hl j hj⟩
  rw [he, card_range]

/-- With full prefixes through `T`, contiguous items and strictly ordered guard slots
below `T`, exactly one item runs at each guard slot. The item work before guard job
`k < S` is twice its slot minus `k`. -/
theorem guard_work (hg : Steps S g) (ht : ∀ i < S, g i < T)
    (hp : ∀ t ≤ T, (∑ i ∈ range S, if g i < t then 1 else 0) +
      processed a s t = 2 * t) (hk : k < S) :
    k + processed a s (g k) = 2 * g k ∧ (active a s (g k)).card = 1 := by
  have h₁ := hp (g k) (ht _ hk).le
  have h₂ := hp (g k + 1) (ht _ hk)
  rw [guard_count hg hk.le (fun i hi => by
    have := hg.distance hi.le hk
    omega) (fun _ => le_rfl)] at h₁
  rw [guard_count hg hk (fun i hi => by
    have := hg.distance (show i ≤ k by omega) hk
    omega) (fun h => hg k h), processed_succ] at h₂
  exact ⟨h₁, by omega⟩

private theorem pause_entry (hg : Steps S g) (ht : ∀ i < S, g i < T)
    (hp : ∀ t ≤ T, (∑ i ∈ range S, if g i < t then 1 else 0) +
      processed a s t = 2 * t) (hk : k + 1 < S) (hh : g k + 1 < g (k + 1)) :
    (active a s (g k + 1)).card = 2 := by
  have h₁ := hp (g k + 1) (by have := ht _ hk; omega)
  have h₂ := hp (g k + 2) (by have := ht _ hk; omega)
  have he : ∀ t, g k < t → t ≤ g (k + 1) →
      (∑ i ∈ range S, if g i < t then 1 else 0) = k + 1 :=
    fun t h₁ h₂ => guard_count hg hk.le (fun i hi => by
      have := hg.distance (show i ≤ k by omega) (by omega)
      omega) (fun _ => h₂)
  rw [he _ (by omega) (by omega)] at h₁
  rw [he _ (by omega) (by omega), processed_succ a s (g k + 1)] at h₂
  omega

/-- Under full occupancy, strict guard order within the horizon, and contiguous items longer than
`P`, each nonempty pause is centered at its cut and gives an exact completed prefix
if all lengths and the bin length `B ≥ 3` are multiples of `M > 2*P`. -/
theorem cut_prefix (hb : 3 ≤ B) (hm : 2 * P < M) (hd : M ∣ B)
    (hl : ∀ j, P < a j) (ha : ∀ j, M ∣ a j)
    (hg : Steps (guardSize P B) g) (ht : ∀ k < guardSize P B, g k < horizon P B)
    (hp : ∀ t ≤ horizon P B, (∑ i ∈ range (guardSize P B), if g i < t then 1 else 0) +
      processed a s t = 2 * t)
    (i : ℕ) (hi : i < P) (hh : before B g i < after B g i) :
    before B g i + after B g i = 2 * i + 1 ∧
      (∑ j ∈ finished a s (g (mark B i + 1)), a j) = (i + 1) * B := by
  let k := mark B i
  have hk : k + 1 < guardSize P B := mark_lt B hi
  have hk' : k < guardSize P B := by omega
  have h₁ : k + 1 + before B g i = g k + 1 := by
    change k + 1 + (g k - k) = _
    have := hg.early hk'
    omega
  have h₂ : k + 1 + after B g i = g (k + 1) := Nat.add_sub_of_le (hg.early hk)
  have h₃ : k + 1 + 2 * i + 1 = (i + 1) * B := by
    have := congrArg ((i + 1) * ·) (Nat.sub_add_cancel (show 2 ≤ B by omega))
    rw [mul_add] at this
    change (i + 1) * (B - 2) + 1 + 2 * i + 1 = _
    omega
  have he := guard_work hg ht hp hk'
  have hx := guard_work hg ht hp hk
  have hr := pause_entry hg ht hp hk (by omega)
  rw [← h₂]
  apply pause_midpoint (r := k + 1) (by omega) hi hh ((hg.pauses hb ht).bound i hi)
    h₃ hm hd hl ha
  · rw [h₁, Nat.add_sub_cancel, he.2, hr]
    decide
  · rw [h₂, hx.2]
  · rw [h₂]
    omega

/-- For contiguous items longer than `P`, all multiples of `M > 2*P` as is
`B ≥ 3`, full occupancy and reward at least the budget in a strictly ordered
guard schedule within the horizon give an exact completed prefix at every cut. -/
theorem aligned (hb : 3 ≤ B) (hm : 2 * P < M) (hd : M ∣ B)
    (hl : ∀ j, P < a j) (ha : ∀ j, M ∣ a j)
    (hg : Steps (guardSize P B) g) (ht : ∀ k < guardSize P B, g k < horizon P B)
    (hp : ∀ t ≤ horizon P B, (∑ i ∈ range (guardSize P B), if g i < t then 1 else 0) +
      processed a s t = 2 * t)
    (hr : budget P P ≤ reward P B g) :
    ∀ i < P, (∑ j ∈ finished a s (g (mark B i + 1)), a j) = (i + 1) * B := by
  have hc := cut_prefix hb hm hd hl ha hg ht hp
  have hs := (hg.pauses hb ht).singletons (fun i hi hh => (hc i hi hh).1) hr
  intro i hi
  exact (hc i hi (by rw [(hs i hi).1, (hs i hi).2]; omega)).2

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
