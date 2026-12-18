/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Basic

/-!
# Brown's criterion for complete sequences

A subset sum uses finitely many distinct indices. If the sequence has repeated values,
separate occurrences may therefore contribute separately. The proof fills the whole interval
of sums up to the sum of each prefix.

## References

* V. E. Hoggatt, Jr. and B. Chow, *Some Theorems on Completeness*, Fibonacci Quarterly 10
  (1972), §1, Theorem 1, p. 551, reporting Brown's criterion.
  <https://fq.math.ca/Scanned/10-5/hoggatt1-a.pdf>
-/

namespace MathlibExt.NumberTheory

open Finset

private lemma subset_sum_of_prefix_bound (a : ℕ → ℕ)
    (h : ∀ k, a k ≤ 1 + ∑ i ∈ range k, a i) (n m : ℕ) (hm : m ≤ ∑ i ∈ range n, a i) :
    ∃ s ⊆ range n, ∑ i ∈ s, a i = m := by
  induction n generalizing m with
  | zero => simp_all
  | succ n ih =>
    rw [sum_range_succ] at hm
    by_cases hn : m ≤ ∑ i ∈ range n, a i
    · obtain ⟨s, hs, he⟩ := ih m hn
      exact ⟨s, hs.trans (range_subset_range.mpr n.le_succ), he⟩
    · have han : a n ≤ m := (h n).trans (by omega)
      obtain ⟨s, hs, he⟩ := ih (m - a n) (by omega)
      have hns : n ∉ s := fun H ↦ (notMem_range_self) (hs H)
      refine ⟨insert n s, insert_subset (mem_range.mpr n.lt_succ_self)
        (hs.trans (range_subset_range.mpr n.le_succ)), ?_⟩
      rw [sum_insert hns, he]; omega

/-- **Brown's completeness criterion.** Let $(a_n)_{n\ge0}$ be a nondecreasing sequence of
positive integers. Every positive integer is the sum of terms at finitely many distinct indices
if and only if $a_0=1$ and $a_{n+1}\le 1+\sum_{i=0}^n a_i$ for every $n\ge0$.

Source: V. E. Hoggatt, Jr. and B. Chow, *Some Theorems on Completeness*, Fibonacci Quarterly 10
(1972), §1, Theorem 1, p. 551 (Brown's criterion in one-based indexing),
<https://fq.math.ca/Scanned/10-5/hoggatt1-a.pdf>. -/
public theorem complete_sequence_iff_prefix_bound (a : ℕ → ℕ) (hmono : Monotone a)
    (hpos : ∀ n, 0 < a n) :
    (∀ m : ℕ, 0 < m → ∃ s : Finset ℕ, ∑ i ∈ s, a i = m) ↔
      a 0 = 1 ∧ ∀ n, a (n + 1) ≤ 1 + ∑ i ∈ range (n + 1), a i := by
  constructor
  · intro h
    have bound (k : ℕ) : a k ≤ 1 + ∑ i ∈ range k, a i := by
      obtain ⟨s, hs⟩ := h (1 + ∑ i ∈ range k, a i) (by omega)
      by_cases hsub : s ⊆ range k
      · have hle := sum_le_sum_of_subset_of_nonneg hsub (f := a) (fun _ _ _ ↦ Nat.zero_le _)
        omega
      · obtain ⟨i, hi, hik⟩ := not_subset.mp hsub
        exact (hmono (by simpa using hik)).trans
          (hs ▸ single_le_sum (fun j _ ↦ Nat.zero_le (a j)) hi)
    refine ⟨?_, fun n ↦ bound (n+1)⟩
    have := bound 0
    simp only [range_zero, sum_empty, add_zero] at this
    have := hpos 0
    omega
  · rintro ⟨h0, h⟩ m _
    have hfull (k : ℕ) : a k ≤ 1 + ∑ i ∈ range k, a i := by
      cases k with
      | zero => simp [h0]
      | succ k => exact h k
    have hm : m ≤ ∑ i ∈ range m, a i := by
      simpa using (sum_le_sum (s := range m) (fun i _ ↦ hpos i) : (∑ _i ∈ range m, 1) ≤ _)
    obtain ⟨s, _, hs⟩ := subset_sum_of_prefix_bound a hfull m m hm
    exact ⟨s, hs⟩

end MathlibExt.NumberTheory
