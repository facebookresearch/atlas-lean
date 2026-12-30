/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LearningTheory.DistributionLearningUpper
public import MathlibExt.Probability.MarkovMixing
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High-probability total variation bound for the empirical distribution

How many samples are enough to learn a distribution on $k$ points to total variation $\varepsilon$
with probability $1 - \delta$? The empirical distribution of $n$ independent samples is within total
variation $\varepsilon$ of the true distribution with probability at least $1 - \delta$ as soon as
$n \ge \max(k/\varepsilon^2, (2/\varepsilon^2) \ln(2/\delta))$.

* `highProbability_tvDist_empFreq_le`: for $k \ge 1$, a distribution $p$ on $\{0, \dots, k - 1\}$,
  $\varepsilon > 0$, $\delta > 0$ and a number $n$ of samples with $n \ge k/\varepsilon^2$ and
  $n \ge (2/\varepsilon^2) \ln(2/\delta)$, the samples whose empirical distribution $\hat p$ has
  $d_{TV}(\hat p, p) \le \varepsilon$ have total probability at least $1 - \delta$, where
  $d_{TV}(q, r) = \frac12 \sum_i |q(i) - r(i)|$.

**Reading.** For $k \ge 1$, $\varepsilon > 0$ and $\delta > 0$: the term $k/\varepsilon^2$ makes the
mean total variation, at most $\frac12 \sqrt{k/n}$, at most $\varepsilon/2$, and the term
$(2/\varepsilon^2) \ln(2/\delta)$ pays for the deviation above the mean. The conditions
$\varepsilon \le 1$ and $\delta < 1$ of the source are not needed: for $\delta \ge 1$ the statement
says nothing, and $n \ge 1$ follows from $k \ge 1$.

## References

* C. L. Canonne, *A short note on learning discrete distributions*, arXiv:2002.11457 (2020).
-/

@[expose] public section

namespace MathlibExt.Probability.LearningTheory

open Finset MathlibExt.Probability.MarkovMixing

/-- **For $k \ge 1$, a distribution $p$ on $k$ points, $\varepsilon > 0$, $\delta > 0$ and $n \ge
\max(k/\varepsilon^2, (2/\varepsilon^2) \ln(2/\delta))$, the empirical distribution of $n$
independent samples from $p$ is within total variation $\varepsilon$ of $p$ with probability at
least $1 - \delta$.** Let $k \ge 1$, let $p$ be a probability distribution on $\{0, \dots, k - 1\}$,
and let $n$ samples $x_1, \dots, x_n$ be drawn independently from $p$, so that a sample tuple has
probability $\prod_j p(x_j)$. Let $\hat p(i) = \#\{j : x_j = i\}/n$ be the empirical distribution
and $d_{TV}(q, r) = \frac12 \sum_i |q(i) - r(i)|$. If $\varepsilon > 0$, $\delta > 0$, $n \ge
k/\varepsilon^2$ and $n \ge (2/\varepsilon^2) \ln(2/\delta)$, then the sample tuples with
$d_{TV}(\hat p, p) \le \varepsilon$ have total probability at least $1 - \delta$.

Source: C. L. Canonne, *A short note on learning discrete distributions*, arXiv:2002.11457 (2020),
there for $0 < \varepsilon \le 1$ and $0 < \delta < 1$. Derived here: the statement without these
two conditions, and the proof from the high-probability bound for the empirical frequencies. -/
theorem highProbability_tvDist_empFreq_le {k : ℕ} (hk : 0 < k) (p : PMF (Fin k)) {n : ℕ}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hnk : k / ε ^ 2 ≤ n)
    (hnδ : 2 / ε ^ 2 * Real.log (2 / δ) ≤ n) :
    1 - δ ≤ ∑ x ∈ univ.filter (fun x : Fin n → Fin k =>
      tvDist (empFreq x) (fun i => (p i).toReal) ≤ ε), ∏ j, (p (x j)).toReal := by
  set W : (Fin n → Fin k) → ℝ := fun x => ∏ j, (p (x j)).toReal with hW
  have hW0 : ∀ x, 0 ≤ W x := fun x => prod_nonneg fun j _ => ENNReal.toReal_nonneg
  have hW1 : ∑ x, W x = 1 :=
    FiniteProbability.sum_pi_prod_eq_one (FiniteProbability.sum_toReal_eq_one p)
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · linarith [sum_nonneg fun x (_ : x ∈ univ.filter (fun x : Fin n → Fin k =>
      tvDist (empFreq x) (fun i => (p i).toReal) ≤ ε)) => hW0 x]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hε2 : 0 < ε ^ 2 := by positivity
  have hnR : (0 : ℝ) < n := lt_of_lt_of_le (div_pos hkpos hε2) hnk
  have hn : 0 < n := by exact_mod_cast hnR
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hbound := empFreq_tv_high_probability p hn δ hδ hδ1
  rw [Fintype.card_fin] at hbound
  -- the threshold of the high-probability bound is at most `ε`
  have h1 : Real.sqrt ((k : ℝ) / n) ≤ ε := by
    rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε.le).symm]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hε2] at hnk
    linarith
  have hlog : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have h2 : Real.sqrt (2 * Real.log (1 / δ) / n) ≤ ε := by
    rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε.le).symm]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hnR]
    have : 2 / ε ^ 2 * Real.log (2 / δ) * ε ^ 2 = 2 * Real.log (2 / δ) := by
      field_simp
    nlinarith
  -- the weight of the complement of the event is at most `δ`
  have hbad : ∑ x ∈ univ.filter (fun x : Fin n → Fin k =>
      ¬ tvDist (empFreq x) (fun i => (p i).toReal) ≤ ε), W x ≤ δ := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hW0 x) hbound
    intro x hx
    simp only [mem_filter, mem_univ, true_and, not_le, decide_eq_true_eq] at hx ⊢
    rw [tvDist] at hx
    linarith
  have hsplit := sum_filter_add_sum_filter_not univ
    (fun x : Fin n → Fin k => tvDist (empFreq x) (fun i => (p i).toReal) ≤ ε) W
  rw [hW1] at hsplit
  linarith


end MathlibExt.Probability.LearningTheory
