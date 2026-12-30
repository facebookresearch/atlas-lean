/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

section
namespace MathlibExt.Combinatorics.GaleRyserWanted

/-! # Gale–Ryser theorem -/

/-- **Prefix sum.** For a sequence $r = (r_0, \dots, r_{m-1})$ of natural numbers and a natural
number $k$, the prefix sum of $r$ of length $k$ is $\sum_{i < \min(k, m)} r_i$, the sum of the
first $k$ entries of $r$, or of all entries when $k \ge m$. -/
def prefixSum {m : ℕ} (r : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if h : i < m then r ⟨i, h⟩ else 0

/-- **Prefix sums within the sequence length.** For a sequence $r = (r_0, \dots, r_{m-1})$ of
natural numbers and a natural number $k \le m$, the prefix sum of $r$ of length $k$ equals
$\sum_{i=0}^{k-1} r_i$. -/
theorem prefixSum_eq_sum_fin {m : ℕ} (r : Fin m → ℕ) {k : ℕ} (hk : k ≤ m) :
    prefixSum r k = ∑ i : Fin k, r ⟨i.val, lt_of_lt_of_le i.2 hk⟩ := by
  rw [prefixSum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left (lt_of_lt_of_le i.2 hk)

/-- A column partial sum over the first `k` rows is bounded by `min k` of the full column sum. -/
private lemma col_partial_sum_le {m n : ℕ} {k : ℕ} (hk : k ≤ m)
    (X : Fin m → Fin n → Fin 2) (j : Fin n) :
    ∑ i : Fin k, (X ⟨i.val, lt_of_lt_of_le i.2 hk⟩ j).val
      ≤ min k (∑ i : Fin m, (X i j).val) := by
  refine le_min ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => by omega).trans (by simp)) ?_
  exact (Finset.sum_map Finset.univ (Fin.castLEEmb hk) fun i => (X i j).val).symm.trans_le
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- A prefix sum splits into the first entry and a prefix sum of the tail. -/
private lemma prefixSum_succ {m : ℕ} (r : Fin (m + 1) → ℕ) (k : ℕ) :
    prefixSum r (k + 1) = prefixSum (Fin.tail r) k + r 0 := by
  simp [prefixSum, Finset.sum_range_succ', Fin.tail]

/-- The indicators of the first `e` columns sum to `min n e`. -/
private lemma sum_ite_val_lt (n e : ℕ) :
    ∑ j : Fin n, (if j.val < e then 1 else 0) = min n e := by
  rw [Finset.sum_boole, Fin.card_filter_val_lt, Nat.cast_id]

/-- Decrement the first `e` column sums by one. -/
private def decCol {n : ℕ} (c : Fin n → ℕ) (e : ℕ) : Fin n → ℕ :=
  fun j => c j - if j.val < e then 1 else 0

/-- For nonincreasing column sums `c`, every column with index below `e` has a positive sum,
when `e` is bounded by the number of nonzero columns. -/
private lemma col_pos {n e : ℕ} (c : Fin n → ℕ) (hc : Antitone c)
    (hle : e ≤ ∑ j : Fin n, min 1 (c j)) (j : Fin n) (hj : j.val < e) : 1 ≤ c j := by
  by_contra h0
  have hsum : ∑ i : Fin n, min 1 (c i) ≤ ∑ i : Fin n, if i.val < j.val then 1 else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact min_le_left _ _
    · have := hc (Fin.le_def.mpr (not_lt.mp hi))
      omega
  rw [sum_ite_val_lt] at hsum
  omega

/-- For nonincreasing row sums `r` and column sums `c`, the prefix inequality at `t + 1` gives the
one at `t` for the tail rows and the decremented columns. -/
private lemma preservation {m n : ℕ} (r : Fin (m + 1) → ℕ) (c : Fin n → ℕ)
    (hr : Antitone r) (hc : Antitone c) (t : ℕ)
    (hineq : prefixSum r (t + 1) ≤ ∑ j : Fin n, min (t + 1) (c j)) :
    prefixSum (Fin.tail r) t ≤ ∑ j : Fin n, min t (decCol c (r 0) j) := by
  by_cases h : ∃ j : Fin n, r 0 ≤ j.val ∧ t + 1 ≤ c j
  · -- Each of the first `r 0` columns has sum at least `t + 1`, so it contributes `t`.
    obtain ⟨j₀, hj₀, hcj₀⟩ := h
    calc prefixSum (Fin.tail r) t ≤ t * r 0 := by
          refine (Finset.sum_le_card_nsmul _ _ (r 0) fun i _ => ?_).trans (by simp)
          split_ifs
          exacts [hr (Fin.zero_le _), Nat.zero_le _]
      _ = ∑ j : Fin n, t * (if j.val < r 0 then 1 else 0) := by
          rw [← Finset.mul_sum, sum_ite_val_lt, min_eq_right (hj₀.trans j₀.2.le)]
      _ ≤ ∑ j : Fin n, min t (decCol c (r 0) j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold decCol
          split_ifs with hj
          · have := hc (Fin.le_def.mpr (hj.le.trans hj₀))
            omega
          · simp
  · -- Decrementing lowers each term by at most one, and only in the first `r 0` columns.
    push Not at h
    have hsum : ∑ j : Fin n, min (t + 1) (c j)
        ≤ ∑ j : Fin n, (min t (decCol c (r 0) j) + if j.val < r 0 then 1 else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := h j
      unfold decCol
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, sum_ite_val_lt] at hsum
    rw [prefixSum_succ] at hineq
    omega

/-- Sufficiency: for nonincreasing `r` and `c`, the Gale–Ryser conditions imply a realizing
matrix. The first row fills the first `r 0` columns; the other rows realize the decremented column
sums, sorted into nonincreasing order. -/
private lemma sufficiency (n : ℕ) : ∀ (m : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ),
    Antitone r → Antitone c →
    (∑ i, r i = ∑ j, c j ∧ ∀ k, k ≤ m → prefixSum r k ≤ ∑ j, min k (c j)) →
    ∃ X : Fin m → Fin n → Fin 2,
      (∀ i, ∑ j : Fin n, (X i j).val = r i) ∧
        ∀ j, ∑ i : Fin m, (X i j).val = c j := by
  intro m
  induction m with
  | zero =>
    intro r c _ _ hcond
    have hc0 : ∀ j, c j = 0 := by simpa [eq_comm] using hcond.1
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hc0]⟩
  | succ m IH =>
    rintro r c hr hc ⟨htot, hineq⟩
    have hfirst : r 0 ≤ ∑ j : Fin n, min 1 (c j) := by
      simpa [prefixSum] using hineq 1 (by omega)
    have hrow : ∑ j : Fin n, (if j.val < r 0 then 1 else 0) = r 0 := by
      rw [sum_ite_val_lt, min_eq_right]
      exact hfirst.trans
        ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => min_le_left _ _).trans (by simp))
    have hcol (j : Fin n) : decCol c (r 0) j + (if j.val < r 0 then 1 else 0) = c j := by
      have := col_pos c hc hfirst j
      unfold decCol
      split_ifs <;> omega
    have htot' : ∑ i, Fin.tail r i = ∑ j, decCol c (r 0) j := by
      rw [Fin.sum_univ_succ, ← Finset.sum_congr rfl fun j _ => hcol j, Finset.sum_add_distrib,
        hrow, add_comm] at htot
      exact add_right_cancel htot
    set σ := Tuple.sortDesc (decCol c (r 0))
    obtain ⟨Y, hYrow, hYcol⟩ := IH (Fin.tail r) (decCol c (r 0) ∘ σ)
      (fun _ _ h => hr (Fin.succ_le_succ_iff.mpr h)) (Tuple.antitone_sortDesc _)
      ⟨htot'.trans (Equiv.sum_comp σ _).symm, fun k hk =>
        (preservation r c hr hc k (hineq (k + 1) (by omega))).trans_eq
          (Equiv.sum_comp σ fun j => min k (decCol c (r 0) j)).symm⟩
    refine ⟨Fin.cons (fun j => if j.val < r 0 then 1 else 0) fun i j => Y i (σ.symm j),
      fun i => ?_, fun j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [apply_ite Fin.val] using hrow
      · exact (Equiv.sum_comp σ.symm fun j => (Y i j).val).trans (hYrow i)
    · rw [Fin.sum_univ_succ, add_comm, ← hcol j]
      simp [hYcol, apply_ite Fin.val]

/--
**Gale–Ryser theorem.** Let $r = (r_0, \dots, r_{m-1})$ and $c = (c_0, \dots, c_{n-1})$ be
nonincreasing sequences of natural numbers. There is an $m \times n$ matrix with entries in
$\{0, 1\}$ whose $i$-th row sums to $r_i$ for every $i$ and whose $j$-th column sums to $c_j$ for
every $j$ if and only if $\sum_{i < m} r_i = \sum_{j < n} c_j$ and, for every $k \le m$,
$$\sum_{i < k} r_i \le \sum_{j < n} \min(k, c_j).$$

Proves `Wanted` entry `gale_ryser`.

Source: D. Gale, A theorem on flows in networks, Pacific J. Math. 7
(1957), 1073-1082, DOI 10.2140/pjm.1957.7.1073; H. J. Ryser, Combinatorial
properties of matrices of zeros and ones, Canad. J. Math. 9 (1957),
371-377, DOI 10.4153/CJM-1957-044-3.
-/
theorem gale_ryser {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hr : Antitone r) (hc : Antitone c) :
    (∃ X : Fin m → Fin n → Fin 2,
      (∀ i, ∑ j : Fin n, (X i j).val = r i) ∧
        ∀ j, ∑ i : Fin m, (X i j).val = c j) ↔
      (∑ i : Fin m, r i = ∑ j : Fin n, c j ∧
        ∀ k, k ≤ m → prefixSum r k ≤ ∑ j : Fin n, min k (c j)) := by
  refine ⟨?_, sufficiency n m r c hr hc⟩
  rintro ⟨X, hrow, hcol⟩
  simp_rw [← hcol]
  refine ⟨by simp_rw [← hrow]; exact Finset.sum_comm, fun k hk => ?_⟩
  simp_rw [prefixSum_eq_sum_fin r hk, ← hrow]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => col_partial_sum_le hk X j

end MathlibExt.Combinatorics.GaleRyserWanted
