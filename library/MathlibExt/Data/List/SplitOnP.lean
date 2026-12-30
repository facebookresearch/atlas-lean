/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Counting visits between separators

`List.splitOnP` cuts at every entry satisfying a predicate. Its nonempty pieces are the
maximal contiguous runs of entries not satisfying the predicate. It keeps empty pieces at
marked endpoints and between consecutive marks. `List.splitOnP_spec` reconstructs the input by
interleaving these pieces with the original marked entries, in order.

For a list of visited vertices, length counts visits, not edges or distinct vertices.
-/

public section

namespace List

/-- A list with `k` marked visits splits into exactly `k + 1` gaps, counting empty gaps. -/
theorem length_splitOnP {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.splitOnP p).length = xs.countP p + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [splitOnP_cons_eq_ite_modifyHead, hx, ih]

/-- Concatenating the gaps retains exactly the unmarked entries in their original order. -/
theorem flatten_splitOnP {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.splitOnP p).flatten = xs.filter (fun x => !p x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨g, gs, he⟩ := exists_cons_of_ne_nil (splitOnP_ne_nil p xs)
    rw [he, flatten_cons] at ih
    cases hx : p x <;> simp [splitOnP_cons_eq_ite_modifyHead, hx, he, ih]

/-- For weights in an additive commutative monoid, total weight is the weight of the marked
subsequence plus the sum of the weights of the individual gaps. -/
theorem sum_map_eq_sum_filter_add_sum_splitOnP {α M : Type*} [AddCommMonoid M]
    (p : α → Bool) (w : α → M) (xs : List α) :
    (xs.map w).sum = ((xs.filter p).map w).sum +
      ((xs.splitOnP p).map (fun g => (g.map w).sum)).sum := by
  calc
    _ = ((xs.filter p).map w).sum + ((xs.filter (fun x => !p x)).map w).sum := by
      simpa using (sum_map_filter_add_sum_map_filter_not (fun x => p x = true) w xs).symm
    _ = _ := by simp only [← flatten_splitOnP p xs, map_flatten, sum_flatten, map_map,
      Function.comp_def]

/-- If each gap has natural-number weight at most `b`, the gaps contribute at most
`(xs.countP p + 1) * b` beyond the actual weight of the marked entries. -/
theorem sum_map_le_of_splitOnP {α : Type*} (p : α → Bool) (w : α → ℕ) (xs : List α) {b : ℕ}
    (hg : ∀ g ∈ xs.splitOnP p, (g.map w).sum ≤ b) :
    (xs.map w).sum ≤ ((xs.filter p).map w).sum + (xs.countP p + 1) * b := by
  rw [sum_map_eq_sum_filter_add_sum_splitOnP p w xs]
  apply Nat.add_le_add_left
  simpa [map_const, sum_replicate_nat, length_splitOnP] using
    (sum_le_sum (g := fun _ => b) hg)

/-- If at most `k` entries are marked and each gap contains at most `b` entries, the list has
at most `(k + 1) * (b + 1) - 1` entries. Both budgets may be zero. -/
theorem length_le_of_splitOnP {α : Type*} (p : α → Bool) (xs : List α) {k b : ℕ}
    (hk : xs.countP p ≤ k) (hg : ∀ g ∈ xs.splitOnP p, g.length ≤ b) :
    xs.length ≤ (k + 1) * (b + 1) - 1 := by
  calc
    xs.length ≤ xs.countP p + (xs.countP p + 1) * b := by
      simpa [map_const, sum_replicate_nat, ← countP_eq_length_filter] using
        sum_map_le_of_splitOnP p (fun _ => 1) xs (b := b) (by
          simpa [map_const, sum_replicate_nat] using hg)
    _ ≤ k + (k + 1) * b := Nat.add_le_add hk (Nat.mul_le_mul_right b (Nat.add_le_add_right hk 1))
    _ = _ := by
      rw [Nat.mul_succ]
      omega

/-- Every pair of budgets is attained: there is a Boolean word with exactly `k` true entries,
whose `k + 1` gaps are each exactly `b` false entries long. Its length attains the bound. -/
theorem exists_length_eq_of_splitOnP (k b : ℕ) :
    ∃ xs : List Bool, xs.countP id = k ∧ xs.splitOnP id = replicate (k + 1) (replicate b false) ∧
      xs.length = (k + 1) * (b + 1) - 1 := by
  let gs := replicate (k + 1) (replicate b false)
  let xs := [true].intercalate gs
  have hs : xs.splitOnP id = gs := by
    have he : (fun x : Bool => x == true) = id := by
      funext x
      cases x <;> rfl
    rw [← he, ← splitOn_eq_splitOnP]
    apply splitOn_intercalate
    · intro g hg
      obtain rfl := eq_of_mem_replicate hg
      simp
    · simp [gs]
  have hc : xs.countP id = k := by
    have h := length_splitOnP id xs
    rw [hs] at h
    simpa [gs] using h.symm
  refine ⟨xs, hc, hs, ?_⟩
  have h := sum_map_eq_sum_filter_add_sum_splitOnP id (fun _ => (1 : ℕ)) xs
  simp [← countP_eq_length_filter, hs, gs, hc] at h
  rw [Nat.mul_succ]
  omega

end List
