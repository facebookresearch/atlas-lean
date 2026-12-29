/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scores of skew-symmetric matrices

A reward model gives every answer a score and explains a preference between two answers by the
difference of their scores. Real preferences can be cyclic: $a$ beats $b$, $b$ beats $c$ and $c$
beats $a$. When do scores explain all the preferences, and how much is lost when they do not? This
file works with a finite set of $n$ items and a real matrix $Y$, for instance the log-odds $Y_{ij}$
of preferring the item $i$ to the item $j$, the row means $s_i = (1/n) \sum_j Y_{ij}$, and the
misfit $M(r) = \sum_{i, j} (Y_{ij} - (r_i - r_j))^2$ of scores $r$. Every pair of items is compared,
with the same weight: the misfit runs over all ordered pairs. This is least squares on the log-odds,
not the maximum-likelihood fit of the Bradley–Terry model.

* For any real matrix, every entry is a difference $r_i - r_j$ of scores exactly when every triangle
  sums to zero, $Y_{ij} + Y_{jk} + Y_{ki} = 0$; the row means are then such scores, and any two such
  scores differ by a constant.
* For a skew-symmetric matrix, $Y_{ji} = -Y_{ij}$, every choice of scores satisfies
  $M(r) = M(s) + \sum_{i, j} ((r_i - s_i) - (r_j - s_j))^2$: the row means are the least-squares
  scores, the only ones up to a constant.
* For a skew-symmetric matrix, $M(s) = \frac{1}{3n} \sum_{i, j, k} (Y_{ij} + Y_{jk} + Y_{ki})^2$:
  what the best scores cannot explain is the cycles.
* For rock, paper, scissors, $c$ times its payoff matrix, the best scores are all $0$ and explain
  nothing: the misfit of every choice of scores is at least the whole $\sum_{i, j} Y_{ij}^2 = 6c^2$.

## Results

* `exists_scores_iff`: scores exist exactly when every triangle sums to zero.
* `misfit_eq_misfit_rowMean_add`: the row means are the least-squares scores.
* `misfit_rowMean`: the misfit of the row means and the triangle sums.
* `rockPaperScissors_scores`: rock, paper, scissors.

## Implementation notes

`rowMean` is the vector of row means, with the number of rows as a real number (the mean of an empty
family is $0$), and `misfit` is the sum of the squared residuals over all ordered pairs. Rock,
paper, scissors is the payoff matrix `rockPaperScissors` of `MathlibExt.GameTheory.ZeroSumLP`,
multiplied by $c$.

## References

* X. Jiang, L.-H. Lim, Y. Yao and Y. Ye, *Statistical ranking and combinatorial Hodge theory*,
  Mathematical Programming 127, 2011 (not read; unverified), for least-squares ranking and the
  cycles it leaves.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.Matrix.SkewSymmetricScores

open Finset MathlibExt.GameTheory.ZeroSumLP

variable {ι : Type*} [Fintype ι]

/-! ### Scores and their misfit -/

/-- **Row means of a square matrix.** Let $\iota$ be a finite set of $n$ items and $Y$ a real matrix
indexed by $\iota$. The row means are $s_i = (1/n) \sum_j Y_{ij}$.

Source: introduced here. -/
noncomputable def rowMean (Y : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (∑ j, Y i j) / Fintype.card ι

/-- **Misfit of scores to a matrix of preferences.** Let $\iota$ be a finite set of $n$ items and
$Y$ a real matrix indexed by $\iota$. For scores $r_i$, one for each item, the misfit is $M(r) =
\sum_{i, j} (Y_{ij} - (r_i - r_j))^2$, the sum over all ordered pairs of items.

Source: introduced here. -/
noncomputable def misfit (Y : Matrix ι ι ℝ) (r : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (Y i j - (r i - r j)) ^ 2

-- With a row `i`, the number of rows is not zero, and it times the row mean is the row sum.
private theorem card_mul_rowMean (Y : Matrix ι ι ℝ) (i : ι) :
    (Fintype.card ι : ℝ) * rowMean Y i = ∑ j, Y i j := by
  have : Nonempty ι := ⟨i⟩
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [rowMean, mul_div_cancel₀ _ this]

-- For a skew-symmetric matrix, the row means sum to `0`.
private theorem sum_rowMean {Y : Matrix ι ι ℝ} (hY : ∀ i j, Y j i = -Y i j) :
    ∑ i, rowMean Y i = 0 := by
  have h : ∑ i, ∑ j, Y i j = 0 := by
    have h1 : ∑ i, ∑ j, Y i j = -∑ i, ∑ j, Y i j := by
      calc ∑ i, ∑ j, Y i j = ∑ j, ∑ i, Y i j := sum_comm
        _ = ∑ j, ∑ i, -Y j i := sum_congr rfl fun j _ => sum_congr rfl fun i _ => hY j i
        _ = -∑ i, ∑ j, Y i j := by simp [sum_neg_distrib]
    linarith
  simp only [rowMean, ← sum_div, h, zero_div]

-- For a skew-symmetric matrix, the residual `Y i j - (s i - s j)` of the row means `s` has zero
-- row sums and zero column sums.
private theorem sum_residual {Y : Matrix ι ι ℝ} (hY : ∀ i j, Y j i = -Y i j) :
    (∀ i, ∑ j, (Y i j - (rowMean Y i - rowMean Y j)) = 0) ∧
      ∀ j, ∑ i, (Y i j - (rowMean Y i - rowMean Y j)) = 0 := by
  constructor
  · intro i
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      card_mul_rowMean, sum_rowMean hY]
    ring
  · intro j
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      card_mul_rowMean, sum_rowMean hY]
    have : ∑ i, Y i j = -∑ i, Y j i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => hY j i
    rw [this]
    ring

/-! ### When scores explain the matrix -/

/-- **Every entry of a matrix is a difference of two scores exactly when every triangle sums to
zero; the row means are then such scores, unique up to a constant.** Let $\iota$ be a finite set of
$n$ items and $Y$ a real matrix indexed by $\iota$. Scores are real numbers $r_i$, one for each
item, and the row means are $s_i = (1/n) \sum_j Y_{ij}$. Then:

1. there are scores $r$ with $Y_{ij} = r_i - r_j$ for all $i, j$ if and only if
   $Y_{ij} + Y_{jk} + Y_{ki} = 0$ for all $i, j, k$;
2. if $Y_{ij} + Y_{jk} + Y_{ki} = 0$ for all $i, j, k$, then $Y_{ij} = s_i - s_j$ for all $i, j$;
3. any two scores $r$ and $r'$ with $Y_{ij} = r_i - r_j = r'_i - r'_j$ for all $i, j$ differ by a
   constant: $r'_i = r_i + c$ for one real $c$ and every $i$.

No other condition on $Y$ is needed. When $Y_{ij}$ is the log-odds of preferring the item $i$ to the
item $j$, such scores are a reward that explains every preference.

Source: on a complete graph of comparisons, that the comparisons are differences of scores exactly
when the cycles around triangles vanish is part of the least-squares ranking from pairwise
comparisons and the decomposition of what it leaves into cycles, of X. Jiang, L.-H. Lim, Y. Yao and
Y. Ye, *Statistical ranking and combinatorial Hodge theory*, Mathematical Programming 127, 2011 (not
read; unverified). Derived here: this form for every real matrix, items 2 and 3, with their
proofs. -/
theorem exists_scores_iff (Y : Matrix ι ι ℝ) :
    ((∃ r : ι → ℝ, ∀ i j, Y i j = r i - r j) ↔ ∀ i j k, Y i j + Y j k + Y k i = 0) ∧
    ((∀ i j k, Y i j + Y j k + Y k i = 0) → ∀ i j, Y i j = rowMean Y i - rowMean Y j) ∧
    ∀ r r' : ι → ℝ, (∀ i j, Y i j = r i - r j) → (∀ i j, Y i j = r' i - r' j) →
      ∃ c, ∀ i, r' i = r i + c := by
  have hcyc : (∀ i j k, Y i j + Y j k + Y k i = 0) →
      ∀ i j, Y i j = rowMean Y i - rowMean Y j := by
    intro h i j
    have hdiag : ∀ k, Y k k = 0 := fun k => by have := h k k k; linarith
    have hskew : ∀ a b, Y b a = -Y a b := fun a b => by
      have := h a b b
      rw [hdiag] at this
      linarith
    have hk : ∀ k, Y i j = Y i k - Y j k := fun k => by
      have := h i j k
      have := hskew i k
      linarith
    have hsum : (Fintype.card ι : ℝ) * Y i j =
        (Fintype.card ι : ℝ) * (rowMean Y i - rowMean Y j) := by
      rw [mul_sub, card_mul_rowMean, card_mul_rowMean, ← sum_sub_distrib]
      calc (Fintype.card ι : ℝ) * Y i j = ∑ _k : ι, Y i j := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ = ∑ k, (Y i k - Y j k) := sum_congr rfl fun k _ => hk k
    have : Nonempty ι := ⟨i⟩
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum
  refine ⟨⟨fun ⟨r, hr⟩ i j k => by rw [hr, hr, hr]; ring, fun h => ⟨rowMean Y, hcyc h⟩⟩, hcyc,
    fun r r' hr hr' => ?_⟩
  by_cases hne : Nonempty ι
  · obtain ⟨j⟩ := hne
    refine ⟨r' j - r j, fun i => ?_⟩
    have := hr i j
    have := hr' i j
    linarith
  · exact ⟨0, fun i => (hne ⟨i⟩).elim⟩

/-! ### The best scores -/

/-- **For a skew-symmetric matrix the row means are the least-squares scores, the only ones up to a
constant; the misfit of any other scores is larger by the sum of the squared differences between
their gaps and those of the row means.** Let $\iota$ be a finite set of $n$ items and $Y$ a real
matrix indexed by $\iota$. Scores are real numbers $r_i$, one for each item, and the row means are
$s_i = (1/n) \sum_j Y_{ij}$. Suppose that $Y$ is skew-symmetric: $Y_{ji} = -Y_{ij}$ for all $i, j$.
The misfit of scores $r$ is $M(r) = \sum_{i, j} (Y_{ij} - (r_i - r_j))^2$, the sum over all ordered
pairs of items. Then, for all scores $r$:

1. $M(r) = M(s) + \sum_{i, j} ((r_i - s_i) - (r_j - s_j))^2$;
2. $M(r) = M(s)$ if and only if $r_i = s_i + c$ for one real $c$ and every $i$.

When $Y_{ij}$ is the log-odds of preferring $i$ to $j$, the row means are the rewards that fit the
preferences best in the sense of least squares.

Source: the least-squares scores of pairwise comparisons are those of the least-squares ranking from
pairwise comparisons and the decomposition of what it leaves into cycles, of X. Jiang, L.-H. Lim, Y.
Yao and Y. Ye, *Statistical ranking and combinatorial Hodge theory*, Mathematical Programming 127,
2011 (not read; unverified), where, on a complete graph with equal weights, the least-squares scores
are the Borda count, that is the row means up to a constant. Derived here: this identity, with its
proof. -/
theorem misfit_eq_misfit_rowMean_add {Y : Matrix ι ι ℝ} (hY : ∀ i j, Y j i = -Y i j)
    (r : ι → ℝ) :
    misfit Y r = misfit Y (rowMean Y) +
      ∑ i, ∑ j, ((r i - rowMean Y i) - (r j - rowMean Y j)) ^ 2 ∧
    (misfit Y r = misfit Y (rowMean Y) ↔ ∃ c, ∀ i, r i = rowMean Y i + c) := by
  obtain ⟨hrow, hcol⟩ := sum_residual hY
  set s := rowMean Y with hs
  have c1 : ∑ i, ∑ j, 2 * (Y i j - (s i - s j)) * (r i - s i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_mul, ← mul_sum, hrow i]
    ring
  have c2 : ∑ i, ∑ j, 2 * (Y i j - (s i - s j)) * (r j - s j) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul, ← mul_sum, hcol j]
    ring
  have key : misfit Y r = misfit Y s + ∑ i, ∑ j, ((r i - s i) - (r j - s j)) ^ 2 := by
    have h : misfit Y r = ∑ i, ∑ j, ((Y i j - (s i - s j)) ^ 2 +
        ((r i - s i) - (r j - s j)) ^ 2) - ∑ i, ∑ j, 2 * (Y i j - (s i - s j)) * (r i - s i) +
        ∑ i, ∑ j, 2 * (Y i j - (s i - s j)) * (r j - s j) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [h, c1, c2, misfit]
    simp only [sum_add_distrib]
    ring
  refine ⟨key, ?_⟩
  rw [key]
  constructor
  · intro h
    have h0 : ∑ i, ∑ j, ((r i - s i) - (r j - s j)) ^ 2 = 0 := by linarith
    have hall : ∀ i j, (r i - s i) - (r j - s j) = 0 := by
      intro i j
      have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => sq_nonneg
        ((r i - s i) - (r j - s j)))).mp h0 i (mem_univ i)
      have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
        ((r i - s i) - (r j - s j)))).mp h1 j (mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.mp h2
    by_cases hne : Nonempty ι
    · obtain ⟨j⟩ := hne
      exact ⟨r j - s j, fun i => by linarith [hall i j]⟩
    · exact ⟨0, fun i => (hne ⟨i⟩).elim⟩
  · rintro ⟨c, hc⟩
    have : ∑ i, ∑ j, ((r i - s i) - (r j - s j)) ^ 2 = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [hc i, hc j]; ring
    rw [this, add_zero]

/-! ### What is lost is the triangles -/

/-- **For a skew-symmetric matrix the misfit of the best scores is the sum of the squared triangle
sums divided by three times the number of items.** Let $\iota$ be a finite set of $n$ items and $Y$
a real matrix indexed by $\iota$. Scores are real numbers $r_i$, one for each item, and the row
means are $s_i = (1/n) \sum_j Y_{ij}$. Suppose that $Y$ is skew-symmetric: $Y_{ji} = -Y_{ij}$ for
all $i, j$. The misfit of scores $r$ is $M(r) = \sum_{i, j} (Y_{ij} - (r_i - r_j))^2$, the sum over
all ordered pairs of items. Then $M(s) = \frac{1}{3n} \sum_{i, j, k} (Y_{ij} + Y_{jk} + Y_{ki})^2$,
the sum over all ordered triples of items; with no item both sides are $0$.

When $Y_{ij}$ is the log-odds of preferring $i$ to $j$, what no reward explains is measured by the
sums of the log-odds around the triangles.

Source: that what the least-squares scores leave is made of cycles is part of the least-squares
ranking from pairwise comparisons and the decomposition of what it leaves into cycles, of X. Jiang,
L.-H. Lim, Y. Yao and Y. Ye, *Statistical ranking and combinatorial Hodge theory*, Mathematical
Programming 127, 2011 (not read; unverified). Derived here: this formula with the factor $1/(3n)$,
with its proof. -/
theorem misfit_rowMean {Y : Matrix ι ι ℝ} (hY : ∀ i j, Y j i = -Y i j) :
    misfit Y (rowMean Y) =
      (∑ i, ∑ j, ∑ k, (Y i j + Y j k + Y k i) ^ 2) / (3 * Fintype.card ι) := by
  obtain ⟨hrow, hcol⟩ := sum_residual hY
  set s := rowMean Y with hs
  set R : ι → ι → ℝ := fun i j => Y i j - (s i - s j) with hR
  have hrow' : ∀ i, ∑ j, R i j = 0 := hrow
  have hcol' : ∀ j, ∑ i, R i j = 0 := hcol
  have hT : ∀ i j k, (Y i j + Y j k + Y k i) ^ 2 = R i j ^ 2 + R j k ^ 2 + R k i ^ 2 +
      2 * (R i j * R j k) + 2 * (R j k * R k i) + 2 * (R k i * R i j) := fun i j k => by
    simp only [hR]
    ring
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have t1 : ∑ i, ∑ j, ∑ _k : ι, R i j ^ 2 = n * ∑ i, ∑ j, R i j ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum, ← hn]
  have t2 : ∑ _i : ι, ∑ j, ∑ k, R j k ^ 2 = n * ∑ i, ∑ j, R i j ^ 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← hn]
  have t3 : ∑ i, ∑ _j : ι, ∑ k, R k i ^ 2 = n * ∑ i, ∑ j, R i j ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← hn]
    rw [sum_comm]
  have t4 : ∑ i, ∑ j, ∑ k, 2 * (R i j * R j k) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [← mul_sum, ← mul_sum, hrow' j]
    ring
  have t5 : ∑ i, ∑ j, ∑ k, 2 * (R j k * R k i) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [← mul_sum, ← mul_sum, hrow' k]
    ring
  have t6 : ∑ i, ∑ j, ∑ k, 2 * (R k i * R i j) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    simp_rw [mul_comm (R _ i) (R i j)]
    rw [← mul_sum, ← mul_sum, hcol' i]
    ring
  have hsq : ∑ i, ∑ j, ∑ k, (Y i j + Y j k + Y k i) ^ 2 = 3 * n * ∑ i, ∑ j, R i j ^ 2 := by
    simp only [hT, sum_add_distrib]
    rw [t1, t2, t3, t4, t5, t6]
    ring
  rw [hsq]
  have hm : misfit Y s = ∑ i, ∑ j, R i j ^ 2 := rfl
  rw [hm]
  by_cases h0 : n = 0
  · have : IsEmpty ι := by
      rw [hn] at h0
      exact Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    simp
  · field_simp

/-! ### Rock, paper, scissors -/

/-- **For rock, paper, scissors the best scores are all zero, and no scores have a misfit below the
whole sum of the squared entries.** Let $c$ be a real number and $Y$ the matrix with the rows
$(0, -c, c)$, $(c, 0, -c)$ and $(-c, c, 0)$, indexed by rock, paper and scissors: $c$ times the
payoff of the row item against the column item in rock, paper, scissors. With the row means
$s_i = (1/3) \sum_j Y_{ij}$ and the misfit $M(r) = \sum_{i, j} (Y_{ij} - (r_i - r_j))^2$ of scores
$r$:

1. every row mean is $0$;
2. $M(s) = \sum_{i, j} Y_{ij}^2$;
3. $\sum_{i, j} Y_{ij}^2 = 6c^2$;
4. $M(r) \ge 6c^2$ for all scores $r$.

When $Y_{ij}$ is the log-odds of preferring $i$ to $j$, preferences in a perfect cycle are not
explained at all by any reward.

Source: derived here. -/
theorem rockPaperScissors_scores (c : ℝ) :
    (∀ i, rowMean (c • rockPaperScissors) i = 0) ∧
    misfit (c • rockPaperScissors) (rowMean (c • rockPaperScissors)) =
      ∑ i, ∑ j, (c • rockPaperScissors) i j ^ 2 ∧
    ∑ i, ∑ j, (c • rockPaperScissors) i j ^ 2 = 6 * c ^ 2 ∧
    ∀ r, 6 * c ^ 2 ≤ misfit (c • rockPaperScissors) r := by
  have hmean : ∀ i, rowMean (c • rockPaperScissors) i = 0 := by
    intro i
    fin_cases i <;> simp [rowMean, rockPaperScissors, Fin.sum_univ_three]
  have hmis : misfit (c • rockPaperScissors) (rowMean (c • rockPaperScissors)) =
      ∑ i, ∑ j, (c • rockPaperScissors) i j ^ 2 := by
    simp only [misfit, hmean, sub_zero]
  have hsq : ∑ i, ∑ j, (c • rockPaperScissors) i j ^ 2 = 6 * c ^ 2 := by
    simp [rockPaperScissors, Fin.sum_univ_three]
    ring
  have hskew : ∀ i j, (c • rockPaperScissors) j i = -(c • rockPaperScissors) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rockPaperScissors]
  refine ⟨hmean, hmis, hsq, fun r => ?_⟩
  rw [(misfit_eq_misfit_rowMean_add hskew r).1, hmis, hsq]
  have : 0 ≤ ∑ i, ∑ j, ((r i - rowMean (c • rockPaperScissors) i) -
      (r j - rowMean (c • rockPaperScissors) j)) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  linarith

end MathlibExt.LinearAlgebra.Matrix.SkewSymmetricScores
