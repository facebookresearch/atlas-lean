/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RankDistances
import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean and variance of Spearman's footrule for a uniformly random ranking

Spearman's footrule measures how far a ranking $\pi$ of $n$ items, numbered $0, \dots, n - 1$, is
from the identity: $D(\pi) = \sum_i |\pi(i) - i|$, the total displacement. If the ranking is drawn
uniformly among the $n!$ orders, how large is $D$, and how much does it vary?

* `expect_spearmanFootrule`: for $n \ge 1$, the mean of $D$ over the $n!$ orders is $(n^2 - 1)/3$.
* `variance_spearmanFootrule`: for $n \ge 2$, the variance of $D$ over the $n!$ orders, the mean of
  $D^2$ minus the square of the mean of $D$, is $(n + 1)(2n^2 + 7)/45$.

**Reading.** A random ranking of $10$ items is displaced by $33$ positions in all on average, with
the variance $253/5$; for $3$ items the mean is $8/3$ and the variance $20/9$, for $4$ items $5$ and
$13/3$. For $n = 0$ the one empty order has $D = 0$, not $-1/3$, and for $n = 1$ the variance is
$0$, not $2/5$: the hypotheses $n \ge 1$ and $n \ge 2$ are needed (tests).

## References

* P. Diaconis and R. L. Graham, *Spearman's footrule as a measure of disarray*, Journal of the Royal
  Statistical Society, Series B 39 (1977).
-/

@[expose] public section

namespace MetaMathlibExt.FootruleRandomRanking

open Finset MetaMathlibExt
open scoped BigOperators

/-! ### One and two positions of a uniformly random order -/

-- `KruskalWallis.permAverage`, the average over rankings, is the mean under the uniform law.
private theorem permAverage_eq_expect {N : ℕ} (f : Equiv.Perm (Fin N) → ℝ) :
    MathlibExt.Probability.Statistics.KruskalWallis.permAverage f = 𝔼 π, f π := by
  rw [MathlibExt.Probability.Statistics.KruskalWallis.permAverage, Fintype.expect_eq_sum_div_card,
    Fintype.card_perm, Fintype.card_fin]

-- Under a uniformly random order, the item at a fixed position is uniform, from
-- `KruskalWallis.permAverage_apply`.
private theorem expect_perm_apply {N : ℕ} (i : Fin N) (f : Fin N → ℝ) :
    𝔼 π : Equiv.Perm (Fin N), f (π i) = 𝔼 a, f a := by
  rw [← permAverage_eq_expect (fun π => f (π i)),
    MathlibExt.Probability.Statistics.KruskalWallis.permAverage_apply,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]

-- Under a uniformly random order, the items at two fixed positions form a uniform pair of
-- distinct items, from `KruskalWallis.permAverage_pair`.
private theorem expect_perm_apply_two {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (g : Fin N → Fin N → ℝ) :
    𝔼 π : Equiv.Perm (Fin N), g (π i) (π j) =
      (∑ a, ∑ b with b ≠ a, g a b) / (N * (N - 1)) := by
  -- every ordered pair of distinct positions has the same mean, by `KruskalWallis.permAverage_pair`
  have h : ∀ a b : Fin N, a ≠ b →
      𝔼 π : Equiv.Perm (Fin N), g (π a) (π b) = 𝔼 π : Equiv.Perm (Fin N), g (π i) (π j) := by
    intro a b hab
    rw [← permAverage_eq_expect, ← permAverage_eq_expect,
      MathlibExt.Probability.Statistics.KruskalWallis.permAverage_pair hij hab]
  have hsum : ∀ π : Equiv.Perm (Fin N),
      ∑ a, ∑ b with b ≠ a, g (π a) (π b) = ∑ a, ∑ b with b ≠ a, g a b := by
    intro π
    rw [← Equiv.sum_comp π (fun a => ∑ b with b ≠ a, g a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_equiv π (by simp) fun b _ => rfl
  have hcard : (∑ a : Fin N, ∑ b with b ≠ a, (1 : ℝ)) = N * (N - 1) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∀ a : Fin N, (#{b | b ≠ a} : ℝ) = N - 1 := fun a => by
      rw [Finset.filter_ne' Finset.univ a, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.one_le_iff_ne_zero.2
          (Nat.ne_zero_of_lt i.isLt)), Nat.cast_one]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN2 : (N : ℝ) * (N - 1) ≠ 0 := by
    have h2 : 2 ≤ N := by
      rcases Nat.lt_or_ge N 2 with h | h
      · exfalso; apply hij; ext; omega
      · exact h
    have : (2 : ℝ) ≤ N := by exact_mod_cast h2
    exact mul_ne_zero (by linarith) (by linarith)
  rw [eq_div_iff hN2, ← hcard]
  calc (𝔼 π : Equiv.Perm (Fin N), g (π i) (π j)) * ∑ a : Fin N, ∑ b with b ≠ a, (1 : ℝ)
      = ∑ a : Fin N, ∑ b with b ≠ a, 𝔼 π : Equiv.Perm (Fin N), g (π a) (π b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [mul_one, h a b (Ne.symm (Finset.mem_filter.1 hb).2)]
    _ = 𝔼 π : Equiv.Perm (Fin N), ∑ a, ∑ b with b ≠ a, g (π a) (π b) := by
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.expect_sum_comm]
    _ = ∑ a, ∑ b with b ≠ a, g a b := by
        simp_rw [hsum]
        exact Fintype.expect_const _

/-! ### Sums of distances between positions -/

-- The sum of `0, 1, …, m - 1`.
private theorem sum_range_cast (m : ℕ) : ∑ a ∈ range m, (a : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

-- The distances from `m` to the positions `0, …, m - 1` sum to `m (m + 1) / 2`.
private theorem sum_abs_sub_self (m : ℕ) :
    ∑ a ∈ range m, |(a : ℝ) - m| = m * (m + 1) / 2 := by
  have h : ∀ a ∈ range m, |(a : ℝ) - m| = m - a := fun a ha => by
    have : (a : ℝ) < m := by exact_mod_cast mem_range.1 ha
    rw [abs_of_neg (by linarith)]; ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_cast]
  ring

-- The distances from a position `i ≤ m` to `0, …, m - 1` sum to `i² - (m - 1) i + m (m - 1) / 2`.
private theorem sum_abs_sub (m i : ℕ) (hi : i ≤ m) :
    ∑ a ∈ range m, |(a : ℝ) - i| = (i : ℝ) ^ 2 - (m - 1) * i + m * (m - 1) / 2 := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    subst this; simp
  | succ m ih =>
    rcases Nat.lt_or_ge m i with h | h
    · have : i = m + 1 := by omega
      subst this
      rw [sum_abs_sub_self]; push_cast; ring
    · have him : (i : ℝ) ≤ m := by exact_mod_cast h
      rw [sum_range_succ, ih h, abs_of_nonneg (by linarith)]
      push_cast; ring

-- The squared distances from a position `i` to `0, …, m - 1`.
private theorem sum_sq_sub (m : ℕ) (i : ℝ) :
    ∑ a ∈ range m, ((a : ℝ) - i) ^ 2 = m * i ^ 2 - m * (m - 1) * i + (m - 1) * m * (2 * m - 1) / 6
    := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

-- Summing the distance sums over the first `m` positions.
private theorem sum_T (N m : ℕ) :
    ∑ i ∈ range m, ((i : ℝ) ^ 2 - (N - 1) * i + N * (N - 1) / 2) =
      ((m : ℝ) - 1) * m * (2 * m - 1) / 6 - (N - 1) * m * (m - 1) / 2 + m * N * (N - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

-- Summing the squared distance sums over the first `m` positions.
private theorem sum_T_sq (N m : ℕ) :
    ∑ i ∈ range m, ((i : ℝ) ^ 2 - (N - 1) * i + N * (N - 1) / 2) ^ 2 =
      1 / 4 * (N : ℝ) ^ 4 * m - 1 / 2 * N ^ 3 * m ^ 2 + 2 / 3 * N ^ 2 * m ^ 3 - 5 / 12 * N ^ 2 * m -
        1 / 2 * N * m ^ 4 + 1 / 2 * N * m ^ 2 + 1 / 5 * m ^ 5 - 1 / 3 * m ^ 3 + 2 / 15 * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

-- Summing the squared distances over the first `m` positions.
private theorem sum_K (N m : ℕ) :
    ∑ i ∈ range m, ((N : ℝ) * i ^ 2 - N * (N - 1) * i + (N - 1) * N * (2 * N - 1) / 6) =
      (N : ℝ) * ((m - 1) * m * (2 * m - 1) / 6) - N * (N - 1) * (m * (m - 1) / 2) +
        m * ((N - 1) * N * (2 * N - 1) / 6) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ### The footrule of a uniformly random order -/

-- The footrule against the identity as a real sum of distances.
private theorem footrule_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (spearmanFootrule π 1 : ℝ) = ∑ i, |(((π i : Fin n) : ℕ) : ℝ) - ((i : ℕ) : ℝ)| := by
  rw [spearmanFootrule_one_eq]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_natAbs]
  push_cast
  rfl

-- The distances from a position to all positions.
private theorem sum_dist {n : ℕ} (i : Fin n) :
    ∑ a : Fin n, |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)| =
      ((i : ℕ) : ℝ) ^ 2 - (n - 1) * (i : ℕ) + n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => |(a : ℝ) - ((i : ℕ) : ℝ)|) n]
  exact sum_abs_sub n i i.isLt.le

-- The sum of all distances between two positions.
private theorem sum_sum_dist (n : ℕ) :
    ∑ i : Fin n, ∑ a : Fin n, |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)| = ((n : ℝ) ^ 3 - n) / 3 := by
  simp_rw [sum_dist]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) ^ 2 - (n - 1) * i + n * (n - 1) / 2) n,
    sum_T]
  ring

-- The sum of the squares of the distance sums.
private theorem sum_sq_sum_dist (n : ℕ) :
    ∑ i : Fin n, (∑ a : Fin n, |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)|) ^ 2 =
      7 / 60 * (n : ℝ) ^ 5 - 1 / 4 * n ^ 3 + 2 / 15 * n := by
  simp_rw [sum_dist]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) ^ 2 - (n - 1) * i + n * (n - 1) / 2) ^ 2) n,
    sum_T_sq]
  ring

-- The sum of the squared distances between two positions.
private theorem sum_sum_dist_sq (n : ℕ) :
    ∑ i : Fin n, ∑ a : Fin n, |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)| ^ 2 =
      (n : ℝ) ^ 2 * (n ^ 2 - 1) / 6 := by
  simp_rw [sq_abs]
  have h : ∀ i : Fin n, ∑ a : Fin n, (((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ 2 =
      (n : ℝ) * ((i : ℕ) : ℝ) ^ 2 - n * (n - 1) * (i : ℕ) + (n - 1) * n * (2 * n - 1) / 6 :=
    fun i => by
      rw [Fin.sum_univ_eq_sum_range (fun a => ((a : ℝ) - ((i : ℕ) : ℝ)) ^ 2) n]
      exact sum_sq_sub n _
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℝ) * (i : ℝ) ^ 2 - n * (n - 1) * i +
    (n - 1) * n * (2 * n - 1) / 6) n, sum_K]
  ring

-- For a symmetric table `d`, the sum over pairs of distinct rows and pairs of distinct columns.
private theorem sum_distinct_pairs {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : ∀ i a, d i a = d a i) :
    ∑ i, ∑ j ∈ univ.erase i, ∑ a, ∑ b ∈ univ.erase a, d i a * d j b =
      (∑ i, ∑ a, d i a) ^ 2 - 2 * ∑ i, (∑ a, d i a) ^ 2 + ∑ i, ∑ a, d i a ^ 2 := by
  set S := ∑ i, ∑ a, d i a
  have hcol : ∀ a, ∑ j, d j a = ∑ b, d a b := fun a => sum_congr rfl fun j _ => hd j a
  have h : ∀ i a, ∑ j ∈ univ.erase i, ∑ b ∈ univ.erase a, d i a * d j b =
      d i a * (S - ∑ b, d i b - ∑ b, d a b + d i a) := by
    intro i a
    simp_rw [← mul_sum]
    congr 1
    have : ∀ j, ∑ b ∈ univ.erase a, d j b = ∑ b, d j b - d j a := fun j =>
      sum_erase_eq_sub (mem_univ a)
    simp_rw [this]
    rw [sum_sub_distrib, sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i), hcol a]
    ring
  calc ∑ i, ∑ j ∈ univ.erase i, ∑ a, ∑ b ∈ univ.erase a, d i a * d j b
      = ∑ i, ∑ a, ∑ j ∈ univ.erase i, ∑ b ∈ univ.erase a, d i a * d j b :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ a, d i a * (S - ∑ b, d i b - ∑ b, d a b + d i a) := by simp_rw [h]
    _ = S * S - ∑ i, (∑ a, d i a) * (∑ b, d i b) - ∑ a, (∑ i, d i a) * (∑ b, d a b) +
          ∑ i, ∑ a, d i a ^ 2 := by
        simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, sq]
        rw [sum_comm (f := fun i a => d i a * ∑ b, d a b)]
        simp only [← sum_mul]
        ring
    _ = _ := by
        simp_rw [hcol, ← sq]
        ring

/-- **For $n \ge 1$, the footrule of a uniformly random ranking of $n$ items has the mean
$(n^2 - 1)/3$.** Let $n \ge 1$, and let $D(\pi) = \sum_i |\pi(i) - i|$ for a permutation $\pi$ of
$\{0, \dots, n - 1\}$. Then the mean of $D$ over the $n!$ permutations is $(n^2 - 1)/3$.

Source: in substance, P. Diaconis and R. L. Graham, *Spearman's footrule as a measure of disarray*,
Journal of the Royal Statistical Society, Series B 39 (1977). -/
theorem expect_spearmanFootrule {n : ℕ} (hn : 1 ≤ n) :
    𝔼 π : Equiv.Perm (Fin n), (spearmanFootrule π 1 : ℝ) = ((n : ℝ) ^ 2 - 1) / 3 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp_rw [footrule_eq]
  rw [Finset.expect_sum_comm, sum_congr rfl fun i _ =>
    expect_perm_apply i (fun a : Fin n => |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)|)]
  simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [← sum_div, sum_sum_dist]
  field_simp

/-- **For $n \ge 2$, the footrule of a uniformly random ranking of $n$ items has the variance
$(n + 1)(2n^2 + 7)/45$.** Let $n \ge 2$, and let $D(\pi) = \sum_i |\pi(i) - i|$ for a permutation
$\pi$ of $\{0, \dots, n - 1\}$. Then the mean of $D^2$ over the $n!$ permutations minus the square
of the mean of $D$ is $(n + 1)(2n^2 + 7)/45$.

Source: in substance, P. Diaconis and R. L. Graham, *Spearman's footrule as a measure of disarray*,
Journal of the Royal Statistical Society, Series B 39 (1977). -/
theorem variance_spearmanFootrule {n : ℕ} (hn : 2 ≤ n) :
    𝔼 π : Equiv.Perm (Fin n), (spearmanFootrule π 1 : ℝ) ^ 2 -
        (𝔼 π : Equiv.Perm (Fin n), (spearmanFootrule π 1 : ℝ)) ^ 2 =
      ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 + 7) / 45 := by
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 1 ≠ 0 := by linarith
  set d : Fin n → Fin n → ℝ := fun i a => |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)| with hd
  have hdsymm : ∀ i a, d i a = d a i := fun i a => abs_sub_comm _ _
  have hmean := expect_spearmanFootrule (n := n) (by omega)
  -- the second moment
  have hsq : 𝔼 π : Equiv.Perm (Fin n), (spearmanFootrule π 1 : ℝ) ^ 2 =
      (∑ i, ∑ a, d i a ^ 2) / n +
        (∑ i, ∑ j ∈ univ.erase i, ∑ a, ∑ b ∈ univ.erase a, d i a * d j b) / (n * (n - 1)) := by
    simp_rw [footrule_eq, sq, sum_mul_sum]
    rw [Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm]
    have hrow : ∀ i : Fin n, ∑ j, 𝔼 π : Equiv.Perm (Fin n),
        |(((π i : Fin n) : ℕ) : ℝ) - ((i : ℕ) : ℝ)| * |(((π j : Fin n) : ℕ) : ℝ) - ((j : ℕ) : ℝ)| =
        (∑ a, d i a ^ 2) / n +
          (∑ j ∈ univ.erase i, ∑ a, ∑ b ∈ univ.erase a, d i a * d j b) / (n * (n - 1)) := by
      intro i
      rw [← add_sum_erase _ _ (mem_univ i)]
      congr 1
      · rw [expect_perm_apply i (fun a : Fin n => d i a * d i a), Fintype.expect_eq_sum_div_card,
          Fintype.card_fin]
        simp_rw [sq]
      · rw [sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [expect_perm_apply_two (Ne.symm (mem_erase.1 hj).1) (fun a b => d i a * d j b)]
        simp_rw [filter_ne' univ]
    rw [sum_congr rfl fun i _ => hrow i, sum_add_distrib, ← sum_div, ← sum_div]
    simp only [sq]
  rw [hsq, hmean, sum_distinct_pairs d hdsymm, sum_sum_dist_sq, sum_sum_dist, sum_sq_sum_dist]
  field_simp
  ring

end MetaMathlibExt.FootruleRandomRanking
