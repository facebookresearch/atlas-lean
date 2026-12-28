/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Statistics.MetaAnalysis
import Mathlib.Algebra.Order.Chebyshev

/-!
# The average over groups and the average over questions

A test has groups of questions of different sizes. One table averages the accuracies of the
groups, another one averages over all questions. When do the two averages agree, can they rank two
models differently, and which one is less noisy?

There are $K$ groups, group $j$ with $n_j$ questions and the accuracy $a_j$, and $N = \sum_j n_j$
questions in all. The average over groups is $M = \frac{1}{K}\sum_j a_j$ (`sampleMean`), the average
over questions is $m = \sum_j n_j a_j / N$.

* `questionMean`: the average over questions $m$.
* `difference_is_covariance`: for $N \ge 1$, $m - M = \mathrm{Cov}(n, a)/(N/K)$, the covariance over
  the groups with equal weights; so $m = M$ exactly when that covariance is $0$, in particular for
  equal sizes or equal accuracies, and $m \ge M$ when larger groups are never less accurate.
* `same_test`: on one test, a model at least as accurate in every group is ranked at least as high
  by both averages, and for any two groups of different sizes there are accuracies in $[0, 1]$ for
  which the average over groups prefers one model and the average over questions the other.
* `different_tests`: two models tested with the group sizes $(90, 10)$ and $(10, 90)$; the average
  over questions prefers the model that is less accurate in both groups, the average over groups
  does not.
* `noise`: for $N$ pairwise independent answers with the same variance $v$, in $K$ groups that
  each have a question, the estimate of $m$ has the variance $v/N$ and the estimate of $M$ the
  variance $(v/K^2)\sum_j 1/n_j$, which is at least $v/N$, with equality for $v > 0$ exactly when
  all groups have the same size.

**Reading.** The two averages answer different questions: how good is the model on a typical group,
and on a typical question. They differ by the covariance of the sizes and the accuracies of the
groups, divided by the mean group size, so a ranking of two models can depend on the choice. The
average over groups does not depend on the sizes: a model that is less accurate in every group never
wins it. The average over questions can mislead when the two models were tested with different
mixtures of groups: in the example with the group sizes $(90, 10)$ and $(10, 90)$ the model that is
less accurate in both groups wins it, because it was tested mostly on the easier group. For pairwise
independent answers of equal variance, the estimate of the average over questions has a variance at
most that of the average over groups, and a smaller one when the sizes differ and the variance is
positive; but the two estimate different quantities unless the covariance is $0$. Not claimed: which
average is right, answers with different variances, dependent answers.

## References

* W. G. Cochran, *The combination of estimates from different experiments*, Biometrics 10
  (1954), 101–129 (not read; unverified).
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, §8.4, equations (8.8), (8.9),
  (8.12)–(8.14) (not read; unverified).
* E. H. Simpson, *The Interpretation of Interaction in Contingency Tables*, J. Roy. Statist. Soc.
  Ser. B 13 (1951), 238–241 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.GroupAverages

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteProbability

/-- **Average over questions.** For a finite set of groups, numbers $n_j$ of questions and real
accuracies $a_j$, the average $\sum_j n_j a_j / \sum_j n_j$ of the accuracies weighted by the
numbers of questions, with $x/0 = 0$; it is the share of right answers among all questions when
$a_j$ is the share of right answers in group $j$.

Source: introduced here. -/
noncomputable def questionMean {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℝ) : ℝ :=
  (∑ j, (n j : ℝ) * a j) / ∑ j, (n j : ℝ)

/-! ### The difference is a covariance -/

-- The average over groups is the sum divided by the number of groups.
private theorem sampleMean_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    sampleMean a = (∑ i, a i) / Fintype.card ι := by
  rw [sampleMean_eq_sum_div]

/-- **For $K$ groups with $N = \sum_j n_j \ge 1$ questions in all and real accuracies $a_j$, the
average over questions minus the average over groups is the covariance of the sizes and the
accuracies over the groups with equal weights, divided by $N/K$; so the two averages agree exactly
when that covariance is $0$, in particular for equal sizes or equal accuracies, and the average over
questions is at least the average over groups when larger groups are never less accurate.** For a
finite set of $K$ groups with $n_j$ questions in group $j$ and real accuracies $a_j$, let
$M(a) = \frac{1}{K}\sum_j a_j$ be the average over groups and $m_n(a) = \sum_j n_j a_j / \sum_j n_j$
the average over questions, with $x/0 = 0$. Let
$\mathrm{Cov}(n, a) = \frac{1}{K}\sum_j (n_j - \bar n)(a_j - M(a))$ with
$\bar n = \frac{1}{K}\sum_j n_j$, and suppose $N = \sum_j n_j \ge 1$. Then:

1. $m_n(a) - M(a) = \mathrm{Cov}(n, a)/(N/K)$;
2. $m_n(a) = M(a)$ if and only if $\mathrm{Cov}(n, a) = 0$;
3. if all $n_j$ are equal, then $m_n(a) = M(a)$;
4. if all $a_j$ are equal, then $m_n(a) = M(a)$;
5. if $a_j \le a_l$ whenever $n_j < n_l$, then $M(a) \le m_n(a)$.

Source: derived here. -/
theorem difference_is_covariance {ι : Type*} [Fintype ι] (n : ι → ℕ) (hN : 0 < ∑ j, n j)
    (a : ι → ℝ) :
    questionMean n a - sampleMean a =
        covariance (fun _ => 1 / (Fintype.card ι : ℝ)) (fun j => (n j : ℝ)) a /
          ((∑ j, (n j : ℝ)) / Fintype.card ι) ∧
      (questionMean n a = sampleMean a ↔
        covariance (fun _ => 1 / (Fintype.card ι : ℝ)) (fun j => (n j : ℝ)) a = 0) ∧
      ((∀ j l, n j = n l) → questionMean n a = sampleMean a) ∧
      ((∀ j l, a j = a l) → questionMean n a = sampleMean a) ∧
      ((Monovary a fun j => (n j : ℝ)) → sampleMean a ≤ questionMean n a) := by
  have hNr : (0 : ℝ) < ∑ i, (n i : ℝ) := by exact_mod_cast hN
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hN
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : ∑ _i : ι, 1 / (Fintype.card ι : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  -- the covariance as a difference of sums
  have hcov : covariance (fun _ => 1 / (Fintype.card ι : ℝ)) (fun i => (n i : ℝ)) a =
      (∑ i, (n i : ℝ) * a i) / Fintype.card ι -
        (∑ i, (n i : ℝ)) / Fintype.card ι * sampleMean a := by
    rw [covariance_eq_sub hp, sampleMean_eq]
    simp only [expectation, ← mul_sum]
    ring
  have hdiff : questionMean n a - sampleMean a =
      covariance (fun _ => 1 / (Fintype.card ι : ℝ)) (fun i => (n i : ℝ)) a /
        ((∑ i, (n i : ℝ)) / Fintype.card ι) := by
    rw [hcov, questionMean]
    field_simp
  have hdpos : 0 < (∑ i, (n i : ℝ)) / Fintype.card ι := div_pos hNr hK
  refine ⟨hdiff, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← sub_eq_zero, hdiff, div_eq_zero_iff, or_iff_left hdpos.ne']
  · obtain ⟨i₀⟩ := hne
    rw [← sub_eq_zero, hdiff, hcov, sampleMean_eq]
    have e1 : ∀ i, (n i : ℝ) = n i₀ := fun i => by rw [h i i₀]
    simp only [e1, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  · obtain ⟨i₀⟩ := hne
    rw [← sub_eq_zero, hdiff, hcov, sampleMean_eq]
    have e1 : ∀ i, a i = a i₀ := fun i => h i i₀
    simp only [e1, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  · have hc := h.sum_mul_sum_le_card_mul_sum
    rw [← sub_nonneg, hdiff]
    refine div_nonneg ?_ hdpos.le
    rw [hcov, sampleMean_eq]
    have e : ∀ i, a i * (n i : ℝ) = (n i : ℝ) * a i := fun i => mul_comm _ _
    simp only [e] at hc
    rw [sub_nonneg, div_mul_div_comm, div_le_div_iff₀ (by positivity) hK]
    nlinarith

/-! ### Two models on the same test -/

-- The average over questions is monotone in the accuracies.
private theorem questionMean_mono {ι : Type*} [Fintype ι] (n : ι → ℕ) {a b : ι → ℝ}
    (h : ∀ i, b i ≤ a i) : questionMean n b ≤ questionMean n a := by
  rw [questionMean, questionMean]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)) (sum_nonneg fun i _ => Nat.cast_nonneg _)

-- The average over groups is monotone in the accuracies.
private theorem sampleMean_mono {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ i, b i ≤ a i) :
    sampleMean b ≤ sampleMean a := by
  rw [sampleMean_eq, sampleMean_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

/-- **For a test with groups of $n_j$ questions, a model at least as accurate as another in every
group is ranked at least as high by the average over groups and by the average over questions, and
for any two groups of different sizes there are accuracies in $[0, 1]$ for which the average over
groups prefers one model and the average over questions the other.** For a finite set of $K$ groups
with $n_j$ questions in group $j$ and real accuracies $a_j$, let $M(a) = \frac{1}{K}\sum_j a_j$ be
the average over groups and $m_n(a) = \sum_j n_j a_j / \sum_j n_j$ the average over questions, with
$x/0 = 0$. Then:

1. for all real accuracies $a$ and $b$ with $b_j \le a_j$ in every group, $M(b) \le M(a)$ and
   $m_n(b) \le m_n(a)$;
2. for all groups $j$ and $l$ with $n_j < n_l$ there are accuracies $a$ and $b$ with values in
   $[0, 1]$ such that $M(b) < M(a)$ and $m_n(a) < m_n(b)$.

Source: derived here. -/
theorem same_test {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    (∀ a b : ι → ℝ, (∀ j, b j ≤ a j) →
      sampleMean b ≤ sampleMean a ∧ questionMean n b ≤ questionMean n a) ∧
    ∀ j l, n j < n l → ∃ a b : ι → ℝ, (∀ k, 0 ≤ a k ∧ a k ≤ 1) ∧ (∀ k, 0 ≤ b k ∧ b k ≤ 1) ∧
      sampleMean b < sampleMean a ∧ questionMean n a < questionMean n b := by
  refine ⟨fun a b h => ⟨sampleMean_mono h, questionMean_mono n h⟩, fun i j hij => ?_⟩
  classical
  have hne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  have hj : (0 : ℝ) < n j := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hij
  have hij' : (n i : ℝ) < n j := by exact_mod_cast hij
  set s : ℝ := ((n i : ℝ) + n j) / (4 * n j) with hs
  -- the first model is better in group `i` and worse in group `j`
  refine ⟨fun k => 1 / 2 + (if k = i then 1 / 2 else 0) - (if k = j then s else 0),
    fun _ => 1 / 2, fun k => ?_, fun _ => by norm_num, ?_, ?_⟩
  · have hs0 : 0 ≤ s := by rw [hs]; positivity
    have hs1 : s ≤ 1 / 2 := by
      rw [hs, div_le_iff₀ (by positivity)]
      linarith
    simp only
    by_cases hki : k = i
    · rw [ite_eq_left hki, ite_eq_right (hki ▸ hne)]
      norm_num
    · rw [ite_eq_right hki]
      by_cases hkj : k = j
      · rw [ite_eq_left hkj]
        constructor <;> linarith
      · rw [ite_eq_right hkj]
        norm_num
  · have hK : (0 : ℝ) < Fintype.card ι := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    rw [sampleMean_eq, sampleMean_eq, div_lt_div_iff_of_pos_right hK]
    simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    have : s < 1 / 2 := by
      rw [hs, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · have hN : (0 : ℝ) < ∑ k, (n k : ℝ) :=
      lt_of_lt_of_le hj (single_le_sum (fun k _ => Nat.cast_nonneg (n k)) (mem_univ j))
    rw [questionMean, questionMean, div_lt_div_iff_of_pos_right hN]
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    have e : (n j : ℝ) * s = ((n i : ℝ) + n j) / 4 := by
      rw [hs]
      field_simp
    rw [e]
    linarith

/-! ### Different tests -/

/-- **For two groups, a model tested on $90$ and $10$ questions with the accuracies $9/10$ and
$3/10$ and a model tested on $10$ and $90$ questions with the accuracies $1$ and $2/5$, the first
model is less accurate in both groups, yet its average over questions $21/25$ is above the $23/50$
of the second, while its average over groups $3/5$ is below the $7/10$ of the second.** For a finite
set of $K$ groups with $n_j$ questions in group $j$ and real accuracies $a_j$, let
$M(a) = \frac{1}{K}\sum_j a_j$ be the average over groups and $m_n(a) = \sum_j n_j a_j / \sum_j n_j$
the average over questions, with $x/0 = 0$. Let $n^A = (90, 10)$, $a = (9/10, 3/10)$,
$n^B = (10, 90)$ and $b = (1, 2/5)$. Then:

1. $a_j < b_j$ in both groups;
2. $m_{n^A}(a) = 21/25$ and $m_{n^B}(b) = 23/50$, so $m_{n^B}(b) < m_{n^A}(a)$;
3. $M(a) = 3/5$ and $M(b) = 7/10$, so $M(a) < M(b)$.

Source: derived here. Background: E. H. Simpson, *The Interpretation of Interaction in Contingency
Tables*, J. Roy. Statist. Soc. Ser. B 13 (1951), 238–241 (not read; unverified). -/
theorem different_tests :
    let nA : Fin 2 → ℕ := ![90, 10]
    let nB : Fin 2 → ℕ := ![10, 90]
    let a : Fin 2 → ℝ := ![9 / 10, 3 / 10]
    let b : Fin 2 → ℝ := ![1, 2 / 5]
    (∀ k, a k < b k) ∧ questionMean nA a = 21 / 25 ∧ questionMean nB b = 23 / 50 ∧
      questionMean nB b < questionMean nA a ∧
      sampleMean a = 3 / 5 ∧ sampleMean b = 7 / 10 ∧ sampleMean a < sampleMean b := by
  intro nA nB a b
  have h1 : questionMean nA a = 21 / 25 := by
    simp [questionMean, nA, a, Fin.sum_univ_two]; norm_num
  have h2 : questionMean nB b = 23 / 50 := by
    simp [questionMean, nB, b, Fin.sum_univ_two]; norm_num
  have h3 : sampleMean a = 3 / 5 := by
    simp [sampleMean_eq, a, Fin.sum_univ_two]; norm_num
  have h4 : sampleMean b = 7 / 10 := by
    simp [sampleMean_eq, b, Fin.sum_univ_two]; norm_num
  refine ⟨fun k => ?_, h1, h2, by rw [h1, h2]; norm_num, h3, h4, by rw [h3, h4]; norm_num⟩
  fin_cases k <;> simp [a, b] <;> norm_num

/-! ### Noise -/

-- The variance of a weighted sum of pairwise independent square-integrable variables. This
-- repeats a private lemma of the meta-analysis module.
private theorem variance_sum_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {X : Fin k → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (c : Fin k → ℝ) :
    Var[fun ω => ∑ i, c i * X i ω; μ] = ∑ i, c i ^ 2 * Var[X i; μ] := by
  have h := IndepFun.variance_sum (μ := μ) (X := fun i ω => c i * X i ω) (s := Finset.univ)
    (fun i _ => (hX i).const_mul (c i))
    (fun i _ j _ hij =>
      (hind hij).comp (measurable_const_mul (c i)) (measurable_const_mul (c j)))
  have he : (∑ i, fun ω => c i * X i ω) = fun ω => ∑ i, c i * X i ω := by
    ext ω; simp [Finset.sum_apply]
  rw [he] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => variance_const_mul (c i) (X i) μ

/-- **For $N$ pairwise independent square-integrable answers with the same variance $v$, in $K$
groups that each have at least one question, with group $j$ of $n_j$ questions, the average over
questions of the group means has the variance $v/N$ and their average over groups the variance
$(v/K^2)\sum_j 1/n_j$, which is at least $v/N$, with equality for $v > 0$ exactly when all groups
have the same size.** Let $X_1, \dots, X_N$ be real random variables on a measure space, pairwise
independent, square-integrable and all of variance $v$ for that measure, and let a map assign to
each question one of $K$ groups so that every group has a question. Let $n_j$ be the number of
questions of group $j$, $\hat A_j$ the mean of the $X_q$ of group $j$,
$\hat M = \frac{1}{K}\sum_j \hat A_j$ and $\hat m = \sum_j n_j \hat A_j / N$. Then:

1. $\mathrm{Var}(\hat m) = v/N$;
2. $\mathrm{Var}(\hat M) = (v/K^2)\sum_j 1/n_j$;
3. $v/N \le (v/K^2)\sum_j 1/n_j$;
4. if $v > 0$, then $v/N = (v/K^2)\sum_j 1/n_j$ if and only if all $n_j$ are equal.

Source: derived here, except that item 2, when the answers of each group are independent draws from
one law and the groups are independent, is the case of the weights $1/K$ and the variances $v$ of
the variance $\sum_j \omega_j^2 \sigma_j^2 / k_j$ of a stratified mean: Art B. Owen, *Monte Carlo
Theory, Methods and Examples*, chapter 8, §8.4, equations (8.8), (8.9), (8.12)–(8.14) (not read;
unverified); and that item 3 for $v > 0$ is a case, for the variances $v/n_j$ of the group means and
the weights $1/K$, of the inequality behind the optimality of inverse-variance weights: W. G.
Cochran, *The combination of estimates from different experiments*, Biometrics 10 (1954), 101–129
(not read; unverified). -/
theorem noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K N : ℕ} (g : Fin N → Fin K)
    (hg : ∀ k, ∃ q, g q = k) {X : Fin N → Ω → ℝ} (hX : ∀ q, MemLp (X q) 2 P)
    (hind : Pairwise fun q r => X q ⟂ᵢ[P] X r) {v : ℝ}
    (hv : ∀ q, Var[X q; P] = v) :
    let n : Fin K → ℕ := fun k => #{q | g q = k}
    let A : Ω → Fin K → ℝ := fun ω k => (∑ q with g q = k, X q ω) / n k
    Var[fun ω => questionMean n (A ω); P] = v / N ∧
      Var[fun ω => sampleMean (A ω); P] = v / K ^ 2 * ∑ k, 1 / (n k : ℝ) ∧
      v / N ≤ v / K ^ 2 * ∑ k, 1 / (n k : ℝ) ∧
      (0 < v → (v / N = v / K ^ 2 * ∑ k, 1 / (n k : ℝ) ↔ ∀ k l, n k = n l)) := by
  intro n A
  -- every group has at least one question, and the sizes add up to `N`
  have hn : ∀ k, (0 : ℝ) < n k := fun k => by
    obtain ⟨q, hq⟩ := hg k
    exact_mod_cast card_pos.2 ⟨q, by simp [hq]⟩
  have hsum : ∑ k, (n k : ℝ) = N := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := univ)
      (f := g) (fun q _ => mem_univ (g q))
    rw [card_univ, Fintype.card_fin] at h
    exact_mod_cast h.symm
  -- the two averages as weighted sums of the answers
  have hm : (fun ω => questionMean n (A ω)) = fun ω => ∑ q, (1 / (N : ℝ)) * X q ω := by
    funext ω
    rw [questionMean, hsum, ← mul_sum, ← sum_fiberwise univ g (fun q => X q ω)]
    have e : ∀ k, (n k : ℝ) * A ω k = ∑ q with g q = k, X q ω := fun k => by
      simp only [A]
      field_simp [(hn k).ne']
    simp only [e]
    ring
  have hM : (fun ω => sampleMean (A ω)) =
      fun ω => ∑ q, (1 / ((K : ℝ) * n (g q))) * X q ω := by
    funext ω
    rw [sampleMean_eq, Fintype.card_fin, ← sum_fiberwise univ g
      (fun q => 1 / ((K : ℝ) * n (g q)) * X q ω), sum_div]
    refine sum_congr rfl fun k _ => ?_
    simp only [A]
    rw [sum_div, sum_div]
    refine sum_congr rfl fun q hq => ?_
    rw [(mem_filter.1 hq).2]
    ring
  have hvarm : Var[fun ω => questionMean n (A ω); P] = v / N := by
    rw [hm, variance_sum_mul hX hind]
    simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp [h0]
    · field_simp
  have hvarM : Var[fun ω => sampleMean (A ω); P] = v / K ^ 2 * ∑ k, 1 / (n k : ℝ) := by
    rw [hM, variance_sum_mul hX hind]
    simp only [hv]
    rw [← sum_fiberwise univ g (fun q => (1 / ((K : ℝ) * n (g q))) ^ 2 * v), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e : ∀ q ∈ ({q | g q = k} : Finset (Fin N)),
        (1 / ((K : ℝ) * n (g q))) ^ 2 * v = (1 / ((K : ℝ) * n k)) ^ 2 * v := fun q hq => by
      rw [(mem_filter.1 hq).2]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    have hk : (0 : ℝ) < n k := hn k
    change (n k : ℝ) * _ = _
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · simp [h0]
    · field_simp
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · -- no groups: then there are no questions
    subst hK0
    have hN0 : N = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact h
      · exact (g ⟨0, h⟩).elim0
    subst hN0
    refine ⟨hvarm, hvarM, by simp, fun _ => ?_⟩
    simp only [Nat.cast_zero, div_zero, univ_eq_empty, sum_empty, mul_zero, true_iff]
    exact fun k => k.elim0
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hNr : (0 : ℝ) < N := by
    rw [← hsum]
    exact sum_pos (fun k _ => hn k) ⟨⟨0, hK0⟩, mem_univ _⟩
  have hN0 : 0 < N := by exact_mod_cast hNr
  set S := ∑ k, 1 / (n k : ℝ) with hS
  refine ⟨hvarm, hvarM, ?_, fun hv0 => ?_⟩
  · -- the inverse-variance inequality with the variances `1 / n k` and the weights `1 / K`
    have hv0 : 0 ≤ v := hv ⟨0, hN0⟩ ▸ variance_nonneg _ _
    have hc : ∑ _k : Fin K, 1 / (K : ℝ) = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h := MathlibExt.Probability.Statistics.MetaAnalysis.inv_sum_inv_le_sum_sq_mul
      (v := fun k => 1 / (n k : ℝ)) (fun k => one_div_pos.2 (hn k)) hc
    simp only [one_div, inv_inv] at h
    rw [hsum] at h
    have h' : 1 / (N : ℝ) ≤ 1 / (K : ℝ) ^ 2 * S := by
      rw [hS, mul_sum]
      convert h using 1
      · rw [one_div]
      · refine sum_congr rfl fun k _ => ?_
        rw [one_div, one_div, inv_pow]
    calc v / N = v * (1 / N) := by ring
      _ ≤ v * (1 / K ^ 2 * S) := mul_le_mul_of_nonneg_left h' hv0
      _ = v / K ^ 2 * S := by ring
  · -- the gap `∑ (n k - N / K)² / n k = N² S / K² - N`
    have hgap : ∑ k, ((n k : ℝ) - N / K) ^ 2 / n k = (N : ℝ) ^ 2 * S / K ^ 2 - N := by
      have e : ∀ k, ((n k : ℝ) - N / K) ^ 2 / n k =
          (n k : ℝ) - 2 * (N / K) + (N / K) ^ 2 * (1 / n k) := fun k => by
        field_simp [(hn k).ne']
        ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← hS]
      field_simp
      ring
    constructor
    · intro heq
      have hNS : (N : ℝ) * S = K ^ 2 := by
        field_simp at heq
        nlinarith [heq]
      have hzero : ∑ k, ((n k : ℝ) - N / K) ^ 2 / n k = 0 := by
        rw [hgap]
        have : (N : ℝ) ^ 2 * S / K ^ 2 = N := by
          rw [show (N : ℝ) ^ 2 * S = N * (N * S) by ring, hNS]
          field_simp
        linarith
      have hall := (sum_eq_zero_iff_of_nonneg fun k _ =>
        div_nonneg (sq_nonneg _) (hn k).le).1 hzero
      have hk : ∀ k, (n k : ℝ) = N / K := fun k => by
        have h := hall k (mem_univ k)
        rw [div_eq_zero_iff, or_iff_left (hn k).ne'] at h
        nlinarith [sq_nonneg ((n k : ℝ) - N / K), pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h]
      intro k l
      exact_mod_cast (hk k).trans (hk l).symm
    · intro h
      have hc : ∀ k, (n k : ℝ) = n ⟨0, hK0⟩ := fun k => by rw [h k ⟨0, hK0⟩]
      have hN' : (N : ℝ) = K * n ⟨0, hK0⟩ := by
        rw [← hsum]
        simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hS' : S = K * (1 / n ⟨0, hK0⟩) := by
        rw [hS]
        simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hN', hS']
      have := hn ⟨0, hK0⟩
      field_simp

end MathlibExt.Probability.Statistics.GroupAverages
