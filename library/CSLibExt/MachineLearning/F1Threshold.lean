/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half the largest score is a threshold that maximizes the F1 score of the expected counts

The subject is the F1 score of the expected counts, not the expectation of the F1 score. Given
finitely many items, a classifier marks a set $S$ of them positive. Item $k$ is positive with
probability $p_k$, so the expected numbers of true positives, false positives and false negatives
are $\mathrm{TP} = \sum_{k \in S} p_k$, $\mathrm{FP} = \sum_{k \in S} (1 - p_k)$ and
$\mathrm{FN} = \sum_{k \notin S} p_k$. The F1 score of these expected counts is
$F(S) = 2\mathrm{TP}/(2\mathrm{TP} + \mathrm{FP} + \mathrm{FN})$, which equals
$F(S) = 2 \sum_{k \in S} p_k / (|S| + \sum_k p_k)$, with the convention $x/0 = 0$. The empty set has
$F = 0$. The theorems hold for all real numbers $p_k$, with $\sum_k p_k > 0$ where stated. When
$\sum_k p_k > 0$, with $F^*$ the largest value of $F$, every maximizer contains every item with
$p_k > F^*/2$ and no item with $p_k < F^*/2$, and the set $\{k : p_k \ge F^*/2\}$ is a maximizer.

* `expectedF1`: the score $F(S)$ of a set $S$, for real $p_k$.
* `expectedF1_eq_counts`: for real $p_k$,
  $F(S) = 2\mathrm{TP}/(2\mathrm{TP} + \mathrm{FP} + \mathrm{FN})$ with $\mathrm{TP}$, $\mathrm{FP}$
  and $\mathrm{FN}$ as above, the expected counts when the $p_k$ are probabilities.
* `expectedF1_insert`: for real $p_k$ with $\sum_k p_k > 0$ and an item $j \notin S$, adding $j$
  increases $F$ exactly when $p_j > F(S)/2$, and keeps it exactly when $p_j = F(S)/2$.
* `maximizer_threshold`: for real $p_k$ with $\sum_k p_k > 0$, a maximizer exists, and every
  maximizer contains every item with $p_k > F^*/2$ and no item with $p_k < F^*/2$; the set
  $\{k : p_k \ge F^*/2\}$ is a maximizer.
* `uninformative`: for a nonempty finite set of items whose $p_k$ all equal the same $\pi > 0$, the
  largest value is $2\pi/(1 + \pi)$, taken at the set of all items.

**Reading.** For probabilities $p_k$ with a positive sum, marking exactly the items with
$p_k \ge F^*/2$ gives a maximizer of the F1 score of the expected counts; the threshold $1/2$ need
not. When the largest value is $2/5$, the threshold $F^*/2$ is $1/5$. For $50$ items, each positive
with probability $1/100$, the set of all items gives the largest value $2/101$ (test).

## References

* Z. C. Lipton, C. Elkan and B. Narayanaswamy, *Optimal Thresholding of Classifiers to Maximize F1
  Measure*, European Conference on Machine Learning and Principles and Practice of Knowledge
  Discovery in Databases (ECML PKDD), 2014.
-/

@[expose] public section

namespace Cslib.MachineLearning.F1Threshold

open Finset

variable {ι : Type*} [Fintype ι]

/-- **The F1 score of the expected counts.** For real numbers $p_k$ indexed by a finite set and a
set $S$ of items marked positive, $F(S) = 2 \sum_{k \in S} p_k / (|S| + \sum_k p_k)$, with the
convention $x/0 = 0$ when $|S| + \sum_k p_k = 0$. For probabilities $p_k$ it is the F1 score
$2\mathrm{TP}/(2\mathrm{TP} + \mathrm{FP} + \mathrm{FN})$ of the expected counts. The empty set
gives $0$.

Source: in substance, the F1 score of expected counts in Z. C. Lipton, C. Elkan and B.
Narayanaswamy, *Optimal Thresholding of Classifiers to Maximize F1 Measure*, ECML PKDD, 2014;
introduced here, as notation. -/
noncomputable def expectedF1 (p : ι → ℝ) (S : Finset ι) : ℝ :=
  2 * (∑ k ∈ S, p k) / (S.card + ∑ k, p k)

-- The denominator is positive when the total is positive.
private lemma den_pos {p : ι → ℝ} (hP : 0 < ∑ k, p k) (S : Finset ι) :
    0 < (S.card : ℝ) + ∑ k, p k := by
  have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  linarith

-- The gap `2 ∑_{k ∈ S} p_k - c (|S| + ∑_k p_k)` to a level `c`.
private noncomputable def gap (p : ι → ℝ) (c : ℝ) (S : Finset ι) : ℝ :=
  ∑ k ∈ S, (2 * p k - c) - c * ∑ k, p k

-- `F(S) ≤ c` exactly when the gap is at most `0`, and likewise for `<` and `=`.
private lemma le_iff_gap {p : ι → ℝ} (hP : 0 < ∑ k, p k) (c : ℝ) (S : Finset ι) :
    (expectedF1 p S ≤ c ↔ gap p c S ≤ 0) ∧ (expectedF1 p S < c ↔ gap p c S < 0) ∧
      (expectedF1 p S = c ↔ gap p c S = 0) := by
  have hD := den_pos hP S
  have hg : gap p c S = 2 * (∑ k ∈ S, p k) - c * (S.card + ∑ k, p k) := by
    simp only [gap, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  unfold expectedF1
  rw [hg]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hD]; constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ hD]; constructor <;> intro h <;> linarith
  · rw [div_eq_iff hD.ne']; constructor <;> intro h <;> linarith

-- Adding an item `j ∉ S` adds `2 p_j - c` to the gap.
private lemma gap_insert [DecidableEq ι] (p : ι → ℝ) (c : ℝ) {S : Finset ι} {j : ι} (hj : j ∉ S) :
    gap p c (insert j S) = gap p c S + (2 * p j - c) := by
  simp only [gap, sum_insert hj]
  ring

/-- **For real $p_k$, $F(S) = 2\mathrm{TP}/(2\mathrm{TP} + \mathrm{FP} + \mathrm{FN})$ with
$\mathrm{TP} = \sum_{k \in S} p_k$, $\mathrm{FP} = \sum_{k \in S} (1 - p_k)$ and
$\mathrm{FN} = \sum_{k \notin S} p_k$, the expected counts when the $p_k$ are probabilities.** Let
$p_k$ be real numbers indexed by a finite set and $S$ a set of items. With
$\mathrm{TP} = \sum_{k \in S} p_k$, $\mathrm{FP} = \sum_{k \in S} (1 - p_k)$ and
$\mathrm{FN} = \sum_{k \notin S} p_k$, the expected counts when the $p_k$ are probabilities, we have
$F(S) = 2\mathrm{TP}/(2\mathrm{TP} + \mathrm{FP} + \mathrm{FN})$, with the convention $x/0 = 0$ on
both sides.

Source: in substance, Z. C. Lipton, C. Elkan and B. Narayanaswamy, *Optimal Thresholding of
Classifiers to Maximize F1 Measure*, ECML PKDD, 2014; derived here. -/
theorem expectedF1_eq_counts [DecidableEq ι] (p : ι → ℝ) (S : Finset ι) :
    expectedF1 p S = 2 * (∑ k ∈ S, p k) /
      (2 * (∑ k ∈ S, p k) + ∑ k ∈ S, (1 - p k) + ∑ k ∈ univ \ S, p k) := by
  unfold expectedF1
  congr 1
  have h := sum_sdiff (f := p) (subset_univ S)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- **For real $p_k$ with $\sum_k p_k > 0$ and an item $j \notin S$, adding $j$ increases
$F(S) = 2 \sum_{k \in S} p_k / (|S| + \sum_k p_k)$ exactly when $p_j > F(S)/2$, and keeps it exactly
when $p_j = F(S)/2$.** Let $p_k$ be real numbers indexed by a finite set with $\sum_k p_k > 0$, $S$
a set of items and $j \notin S$. Then $F(S) < F(S \cup \{j\})$ if and only if $F(S)/2 < p_j$, and
$F(S \cup \{j\}) = F(S)$ if and only if $p_j = F(S)/2$.

Source: in substance, Z. C. Lipton, C. Elkan and B. Narayanaswamy, *Optimal Thresholding of
Classifiers to Maximize F1 Measure*, ECML PKDD, 2014; derived here. -/
theorem expectedF1_insert [DecidableEq ι] {p : ι → ℝ} (hP : 0 < ∑ k, p k) {S : Finset ι} {j : ι}
    (hj : j ∉ S) :
    (expectedF1 p S < expectedF1 p (insert j S) ↔ expectedF1 p S / 2 < p j) ∧
      (expectedF1 p (insert j S) = expectedF1 p S ↔ p j = expectedF1 p S / 2) := by
  set c := expectedF1 p S
  have h0 : gap p c S = 0 := ((le_iff_gap hP c S).2.2).1 rfl
  have hi := gap_insert p c (S := S) hj
  obtain ⟨hle, hlt, heq⟩ := le_iff_gap hP c (insert j S)
  constructor
  · rw [← not_le, hle, hi, h0]
    constructor <;> intro h <;> linarith
  · rw [heq, hi, h0]
    constructor <;> intro h <;> linarith

/-- **For real $p_k$ with $\sum_k p_k > 0$, the score
$F(S) = 2 \sum_{k \in S} p_k / (|S| + \sum_k p_k)$ has a maximizer, and every maximizer contains
every item with $p_k > F^*/2$ and no item with $p_k < F^*/2$, where $F^*$ is the largest value; the
set $\{k : p_k \ge F^*/2\}$ is a maximizer.** Let $p_k$ be real numbers indexed by a finite set with
$\sum_k p_k > 0$. Then some set $M$ satisfies $F(S) \le F(M)$ for every set $S$; and for every such
$M$, with $F^* = F(M)$: every $k$ with $p_k > F^*/2$ is in $M$, no $k$ with $p_k < F^*/2$ is in $M$,
and $F(S) \le F(\{k : p_k \ge F^*/2\})$ for every set $S$.

Source: in substance, Z. C. Lipton, C. Elkan and B. Narayanaswamy, *Optimal Thresholding of
Classifiers to Maximize F1 Measure*, ECML PKDD, 2014; derived here. -/
theorem maximizer_threshold {p : ι → ℝ} (hP : 0 < ∑ k, p k) :
    (∃ M : Finset ι, ∀ S, expectedF1 p S ≤ expectedF1 p M) ∧
    ∀ M : Finset ι, (∀ S, expectedF1 p S ≤ expectedF1 p M) →
      (∀ k, expectedF1 p M / 2 < p k → k ∈ M) ∧ (∀ k, p k < expectedF1 p M / 2 → k ∉ M) ∧
      ∀ S, expectedF1 p S ≤ expectedF1 p (univ.filter fun k => expectedF1 p M / 2 ≤ p k) := by
  classical
  refine ⟨?_, fun M hM => ?_⟩
  · obtain ⟨M, -, hM⟩ := exists_max_image (univ : Finset (Finset ι)) (expectedF1 p)
      ⟨∅, mem_univ _⟩
    exact ⟨M, fun S => hM S (mem_univ S)⟩
  set c := expectedF1 p M
  have h0 : gap p c M = 0 := ((le_iff_gap hP c M).2.2).1 rfl
  -- every set has a nonpositive gap to `c`
  have hall : ∀ S, gap p c S ≤ 0 := fun S => ((le_iff_gap hP c S).1).1 (hM S)
  refine ⟨fun k hk => ?_, fun k hk hkM => ?_, fun S => ?_⟩
  · by_contra hkM
    have := hall (insert k M)
    rw [gap_insert p c hkM, h0] at this
    linarith
  · have h := hall (M.erase k)
    have hi := gap_insert p c (S := M.erase k) (notMem_erase k M)
    rw [insert_erase hkM, h0] at hi
    linarith
  · -- the threshold set has the largest gap, at least that of `M`
    set T := univ.filter fun k => c / 2 ≤ p k
    have hT : gap p c M ≤ gap p c T := by
      have hsplit : ∀ U : Finset ι, ∑ k ∈ U, (2 * p k - c) ≤ ∑ k ∈ T, (2 * p k - c) := by
        intro U
        calc ∑ k ∈ U, (2 * p k - c) ≤ ∑ k ∈ U.filter (fun k => c / 2 ≤ p k), (2 * p k - c) := by
              rw [← sum_filter_add_sum_filter_not U (fun k => c / 2 ≤ p k)]
              have : ∑ k ∈ U.filter (fun k => ¬ c / 2 ≤ p k), (2 * p k - c) ≤ 0 :=
                sum_nonpos fun k hk => by
                  have := (mem_filter.1 hk).2
                  push Not at this
                  linarith
              linarith
          _ ≤ ∑ k ∈ T, (2 * p k - c) := by
              refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ => ?_
              · exact mem_filter.2 ⟨mem_univ k, (mem_filter.1 hk).2⟩
              · have := (mem_filter.1 hk).2
                linarith
      simp only [gap]
      linarith [hsplit M]
    have hTc : c ≤ expectedF1 p T := by
      by_contra hlt
      push Not at hlt
      have := ((le_iff_gap hP c T).2.1).1 hlt
      linarith
    exact (hM S).trans hTc

/-- **For a nonempty finite set of items whose $p_k$ all equal the same $\pi > 0$, the score
$F(S) = 2 \sum_{k \in S} p_k / (|S| + \sum_k p_k)$ takes its largest value $2\pi/(1 + \pi)$ at the
set of all items.** Let $p_k = \pi > 0$ for every item $k$ of a nonempty finite set. Then
$F(S) \le F(\text{all items})$ for every set $S$, and $F(\text{all items}) = 2\pi/(1 + \pi)$.

Source: in substance, Z. C. Lipton, C. Elkan and B. Narayanaswamy, *Optimal Thresholding of
Classifiers to Maximize F1 Measure*, ECML PKDD, 2014; derived here. -/
theorem uninformative [Nonempty ι] {π : ℝ} (hπ : 0 < π) :
    (∀ S : Finset ι, expectedF1 (fun _ : ι => π) S ≤ expectedF1 (fun _ : ι => π) univ) ∧
      expectedF1 (fun _ : ι => π) univ = 2 * π / (1 + π) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hF : ∀ S : Finset ι, expectedF1 (fun _ : ι => π) S = 2 * π * S.card / (S.card + n * π) := by
    intro S
    simp only [expectedF1, sum_const, card_univ, nsmul_eq_mul, hn]
    ring
  refine ⟨fun S => ?_, ?_⟩
  · rw [hF, hF, card_univ, ← hn]
    have hs : (S.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_univ S
    have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hπ.le hπ.le) (sub_nonneg.2 hs), hn0]
  · rw [hF, card_univ, ← hn]
    field_simp

end Cslib.MachineLearning.F1Threshold
