/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PerfectPhylogenyCount
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Set.Card

/-!
# Rooted binary perfect phylogenies by sample size

`PerfectPhylogeny.totalCount` counts trees of a given sample size without fixing the number
of leaves. `totalCount_eq_sum` gives the recurrence and `totalCountSeries_eq` gives the
functional equation for the ordinary generating function as a formal power series.

## References

* [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
  (§3, Propositions 1–2)][shiff2024enumeration] (not read; unverified)
-/

public section

namespace MathlibExt.Biology.Phylogenetics.TreeCount.PerfectPhylogeny

open Finset

/-- For each natural number $s$, the number $b_s$ of rooted binary trees with unordered
children and positive integer leaf labels summing to $s$, with no restriction on the number
of leaves. Trees with just one leaf are included.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§3)][shiff2024enumeration] (not read; unverified). -/
noncomputable def totalCount (s : ℕ) : ℕ :=
  Nat.card {P : PerfectPhylogeny // P.sampleSize = s}

/-- The ordinary generating function $B(z) = \sum_{s \ge 0} b_s z^s$ over the rationals,
where $b_s$ counts rooted binary perfect phylogenies of sample size $s$.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§3)][shiff2024enumeration] (not read; unverified). -/
noncomputable def totalCountSeries : PowerSeries ℚ :=
  PowerSeries.mk fun s => (totalCount s : ℚ)

@[simp] theorem coeff_totalCountSeries (s : ℕ) :
    PowerSeries.coeff s totalCountSeries = (totalCount s : ℚ) := by
  rw [totalCountSeries, PowerSeries.coeff_mk]

/-- For every sample size $s \ge 0$, the total number of rooted binary perfect phylogenies
is the sum of the counts with $n$ leaves for $1 \le n \le s$.

Source: derived here. -/
theorem totalCount_eq_sum_count (s : ℕ) : totalCount s = ∑ n ∈ Icc 1 s, count s n := by
  classical
  have hs := finite_sampleSize_eq s
  have h : Set.MapsTo leafCount (↑hs.toFinset) (↑(Icc 1 s)) := by
    intro P hP
    rw [mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP
    rw [mem_coe, mem_Icc, ← hP]
    refine ⟨Multiset.card_pos.mpr (NonPlaneTree.leaves_ne_zero P.1), ?_⟩
    simpa [leafCount, sampleSize] using Multiset.card_nsmul_le_sum (a := 1) P.2
  change {P : PerfectPhylogeny | P.sampleSize = s}.ncard = _
  rw [Set.ncard_eq_toFinset_card _ hs, card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun n _ => ?_
  have hn : {P : PerfectPhylogeny | P.sampleSize = s ∧ P.leafCount = n}.Finite :=
    hs.subset fun _ hp => hp.1
  change _ = {P : PerfectPhylogeny | P.sampleSize = s ∧ P.leafCount = n}.ncard
  rw [Set.ncard_eq_toFinset_card _ hn]
  congr 1
  ext P
  simp

@[simp] theorem totalCount_zero : totalCount 0 = 0 := by
  simp [totalCount_eq_sum_count]

@[simp] theorem totalCount_one : totalCount 1 = 1 := by
  simp [totalCount_eq_sum_count, count_one 1 le_rfl]

-- Regroup ordered splits by the sample size i of the second subtree instead of the total
-- number n of leaves. The two subtrees have n - j and j leaves respectively.
private theorem sum_ordered_splits (s : ℕ) :
    (∑ n ∈ Icc 2 s, ∑ j ∈ Icc 1 (n - 1), ∑ i ∈ Icc j (s - n + j),
      (1 / 2 : ℚ) * count (s - i) (n - j) * count i j) =
    ∑ i ∈ Icc 1 (s - 1), (1 / 2 : ℚ) * totalCount (s - i) * totalCount i := by
  simp only [totalCount_eq_sum_count, Nat.cast_sum, mul_sum, sum_mul]
  simp only [sum_sigma']
  refine sum_nbij' (fun ⟨n, j, i⟩ => ⟨i, j, n - j⟩) (fun ⟨i, j, k⟩ => ⟨k + j, j, i⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, j, i⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    omega
  · rintro ⟨i, j, k⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    omega
  · rintro ⟨n, j, i⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp [Nat.sub_add_cancel (show j ≤ n by omega)]
  · rintro ⟨i, j, k⟩ _
    simp
  · rintro ⟨n, j, i⟩ _
    rfl

-- On the diagonal both sample size and leaf count double.
private theorem sum_diagonal_splits (s : ℕ) :
    (∑ n ∈ Icc 2 s, if Even s ∧ Even n then (1 / 2 : ℚ) * count (s / 2) (n / 2) else 0) =
      if Even s then (1 / 2 : ℚ) * totalCount (s / 2) else 0 := by
  by_cases hs : Even s
  · simp only [hs, true_and, ite_true, ← sum_filter, totalCount_eq_sum_count, Nat.cast_sum, mul_sum]
    refine sum_nbij' (· / 2) (2 * ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals simp only [mem_filter, mem_Icc, Nat.even_iff]; intros; omega
  · simp [hs]

/-- Let $b_s$ count rooted binary perfect phylogenies of sample size $s$. For each integer
$s \ge 2$,

$$b_s = 1 + \sum_{i=1}^{s-1} \tfrac12 b_{s-i} b_i + d_s,$$

where $d_s = b_{s/2}/2$ for even $s$ and $d_s = 0$ for odd $s$.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§3, Proposition 1)][shiff2024enumeration] (not read; unverified). -/
theorem totalCount_eq_sum (s : ℕ) (hs : 2 ≤ s) :
    (totalCount s : ℚ) = 1 + (∑ i ∈ Icc 1 (s - 1), (1 / 2 : ℚ) * totalCount (s - i) *
      totalCount i) + if Even s then (1 / 2 : ℚ) * totalCount (s / 2) else 0 := by
  have h : Icc 1 s = insert 1 (Icc 2 s) := by
    ext n
    simp only [mem_insert, mem_Icc]
    omega
  rw [totalCount_eq_sum_count, h, sum_insert (by simp), count_one s (by omega), Nat.cast_add,
    Nat.cast_one, Nat.cast_sum, sum_congr rfl (fun n hn => count_eq_sum s n (mem_Icc.mp hn).1
      (mem_Icc.mp hn).2), sum_add_distrib, sum_ordered_splits, sum_diagonal_splits, add_assoc]

private theorem coeff_half_square (s : ℕ) :
    PowerSeries.coeff s ((1 / 2 : ℚ) • totalCountSeries ^ 2) =
      ∑ i ∈ Icc 1 (s - 1), (1 / 2 : ℚ) * totalCount (s - i) * totalCount i := by
  rw [sq, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i totalCountSeries * PowerSeries.coeff j totalCountSeries),
    mul_sum]
  simp only [coeff_totalCountSeries]
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc, mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_sdiff, mem_Icc, mem_range] at hi
    rcases show i = 0 ∨ i = s by omega with rfl | rfl <;> simp
  · intro i _
    ring

/-- The ordinary generating function $B(z)$ for rooted binary perfect phylogenies by sample
size satisfies the following identity of formal power series over the rationals:

$$B(z) = \tfrac12 B(z)^2 + \tfrac12 B(z^2) + \frac{z}{1-z}.$$

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§3, Proposition 2)][shiff2024enumeration] (not read; unverified). -/
theorem totalCountSeries_eq :
    totalCountSeries = (1 / 2 : ℚ) • totalCountSeries ^ 2 +
      (1 / 2 : ℚ) • PowerSeries.expand 2 two_ne_zero totalCountSeries +
      PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
  ext s
  rcases s with _ | s
  · simp [totalCountSeries]
  rw [← countSeries_one, map_add, map_add, coeff_totalCountSeries, coeff_half_square,
    PowerSeries.coeff_smul, PowerSeries.coeff_expand, coeff_totalCountSeries, smul_eq_mul,
    countSeries, PowerSeries.coeff_mk, count_one _ (by omega), Nat.cast_one]
  simp only [← even_iff_two_dvd, mul_ite, mul_zero]
  cases s with
  | zero => simp
  | succ s => rw [totalCount_eq_sum _ (by omega), add_assoc, add_comm 1]

end MathlibExt.Biology.Phylogenetics.TreeCount.PerfectPhylogeny
