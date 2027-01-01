/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Filtering again and again with the same checker

A policy samples answers, a checker accepts some of them, the policy is trained on the accepted
answers, and so on. The checker makes mistakes. Does every round help?

On a finite set of answers, start with a probability vector $\pi_0$ and fixed rates $a(y) \ge 0$. A
round replaces $\pi$ by $\pi(y)\,a(y)/\sum_z \pi(z)\,a(z)$, the zero vector at zero denominator. The
answers of a vector are those with nonzero weight.

* `filterRounds_formula_and_limit`: after $k$ rounds, $\pi_k(y) = \pi_0(y)\, a(y)^k / \sum_z
  \pi_0(z)\, a(z)^k$; when some answer of $\pi_0$ has a positive rate, it is a probability vector
  and it tends to $\pi_0$ conditioned on the answers of $\pi_0$ of largest rate.
* `meanAcceptance_rounds`: mean acceptance never decreases and increases from $k$ to $k+1$ exactly
  when the rates vary on the support of $\pi_k$.
* `successRate_rounds`: if every right answer of $\pi_0$ has a smaller rate than some wrong answer
  of $\pi_0$, the probability $\pi_k(R)$ of the set $R$ of right answers tends to $0$; with rate $r$
  on the right answers and $s < r$ on the wrong ones, the odds of being right, when they are
  defined, are multiplied by $r/s$ at each round if $s > 0$, and $\pi_k(R)$ tends to $1$ when
  $\pi_0(R) > 0$.
* `up_once_then_down`: an example with three answers where the success rate goes from $1/2$ to
  $25/26$ in one round, then decreases at every round and tends to $0$.

So, when some answer of $\pi_0$ has a positive rate, the answers of $\pi_0$ of largest acceptance
rate take all the probability in the end, however rare they were at the start, while the measured
acceptance rate never decreases.

## Implementation notes

One round is the Bayes update of the policy by the acceptance rates, and $k$ rounds are the update
by the rates raised to the power $k$. Policies are real vectors.

## References

* E. Zelikman, Y. Wu, J. Mu and N. D. Goodman, *STaR: Bootstrapping Reasoning With Reasoning*,
  NeurIPS 2022, arXiv:2203.14465, Section 3 and Algorithm 1, line 5 (not read; unverified).
* J. Felsenstein, *Theoretical Evolutionary Genetics*, December 2019, Sections II.2, II.6, II.8 and
  VIII.2 (not read; unverified), for haploid selection.
* R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press, Oxford, 1930 (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.RepeatedFiltering

open Finset Filter Topology MathlibExt.Probability.Statistics.Bayesian

variable {Y : Type*} [Fintype Y]

/-- **Rounds of filtering with the same checker.** Let $Y$ be a finite set and $\pi_0,a:Y\to\mathbb
R$ be real weights and fixed rates. One round replaces $\pi$ by

$$\pi'(y) = \frac{\pi(y)\, a(y)}{\sum_{z \in Y} \pi(z)\, a(z)},$$

the zero function when the denominator is $0$. Iterate $k$ times from $\pi_0$ to obtain $\pi_k$. For
a probability vector and acceptance probabilities with positive accepted mass, one round gives the
conditional law given acceptance.

Source: training on sampled rationales that yield correct answers, which keeps only the answers that
the checker accepts, is the filtering round of E. Zelikman, Y. Wu, J. Mu and N. D. Goodman, *STaR:
Bootstrapping Reasoning With Reasoning*, NeurIPS 2022, arXiv:2203.14465, Section 3 and Algorithm 1,
line 5 (not read; unverified). The fixed-rate update here models exact reweighting rather than
sampled training. -/
noncomputable def filterRounds (π₀ a : Y → ℝ) (k : ℕ) : Y → ℝ :=
  (fun π => finitePosterior π a)^[k] π₀

/-- **Mean acceptance rate after rounds of filtering.** Let $Y$ be finite and $\pi_0,a$ real
functions on $Y$. Obtain $\pi_k$ by $k$ iterations from $\pi_0$ of $\pi\mapsto
(\pi(y)a(y)/\sum_z\pi(z)a(z))_y$, with zero vector at zero denominator. The mean acceptance rate
after $k$ rounds is $A_k = \sum_y \pi_k(y)\, a(y)$.

Source: introduced here as notation. -/
noncomputable def meanAcceptance (π₀ a : Y → ℝ) (k : ℕ) : ℝ :=
  ∑ y, filterRounds π₀ a k y * a y

/-! ### The policy after `k` rounds -/

-- `k` rounds are the sequential Bayes update on `k` copies of the same acceptance rates.
private lemma filterRounds_eq_sequential (π₀ a : Y → ℝ) (k : ℕ) :
    filterRounds π₀ a k = sequentialPosterior π₀ (List.replicate k a) := by
  induction k generalizing π₀ with
  | zero => rfl
  | succ k ih =>
    rw [filterRounds, Function.iterate_succ_apply, ← filterRounds, ih]
    rfl

-- The policy after `k` rounds is `π₀ a^k`, normalized.
private lemma filterRounds_eq {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y) (hπ1 : ∑ y, π₀ y = 1)
    (ha : ∀ y, 0 ≤ a y) (k : ℕ) (y : Y) :
    filterRounds π₀ a k y = π₀ y * a y ^ k / ∑ z, π₀ z * a z ^ k := by
  rw [filterRounds_eq_sequential, sequentialPosterior_eq_finitePosterior_batchLikelihood hπ hπ1
    fun L hL z => by rw [List.eq_of_mem_replicate hL]; exact ha z]
  have hb : ∀ z, batchLikelihood (List.replicate k a) z = a z ^ k := fun z => by
    simp [batchLikelihood, List.map_replicate, List.prod_replicate]
  simp only [finitePosterior, finiteEvidence, hb]

-- The normalizing sum `∑ z, π₀ z a z ^ k` is nonnegative.
private lemma norm_nonneg' {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y) (ha : ∀ y, 0 ≤ a y) (k : ℕ) :
    0 ≤ ∑ z, π₀ z * a z ^ k :=
  sum_nonneg fun z _ => mul_nonneg (hπ z) (pow_nonneg (ha z) k)

-- If some answer of `π₀` has a positive acceptance rate, every normalizing sum is positive.
private lemma norm_pos {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y) (ha : ∀ y, 0 ≤ a y)
    (hpos : 0 < ∑ y, π₀ y * a y) (k : ℕ) : 0 < ∑ z, π₀ z * a z ^ k := by
  obtain ⟨z, -, hz⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := fun y => π₀ y * a y) (by simpa using hpos)
  have h1 : 0 < π₀ z := lt_of_le_of_ne (hπ z) fun h => by simp [← h] at hz
  have h2 : 0 < a z := lt_of_le_of_ne (ha z) fun h => by simp [← h] at hz
  exact lt_of_lt_of_le (mul_pos h1 (pow_pos h2 k)) (single_le_sum
    (f := fun z => π₀ z * a z ^ k) (fun y _ => mul_nonneg (hπ y) (pow_nonneg (ha y) k))
    (mem_univ z))

-- The limit of the policy: `π₀` conditioned on the answers of largest acceptance rate `m`.
private lemma tendsto_filterRounds {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y) (hπ1 : ∑ y, π₀ y = 1)
    (ha : ∀ y, 0 ≤ a y) {m : ℝ} (hm : 0 < m) (hle : ∀ z, π₀ z ≠ 0 → a z ≤ m)
    (hex : ∃ z, π₀ z ≠ 0 ∧ a z = m) (y : Y) :
    Tendsto (fun k => filterRounds π₀ a k y) atTop
      (𝓝 (π₀ y * (if a y = m then 1 else 0) / ∑ z, π₀ z * (if a z = m then 1 else 0))) := by
  -- each term `π₀ z (a z / m)^k` tends to `π₀ z 1{a z = m}`
  have hterm : ∀ z, Tendsto (fun k : ℕ => π₀ z * (a z / m) ^ k) atTop
      (𝓝 (π₀ z * (if a z = m then 1 else 0))) := by
    intro z
    by_cases h0 : π₀ z = 0
    · simp [h0]
    · refine Tendsto.const_mul _ ?_
      by_cases heq : a z = m
      · simp only [heq, div_self hm.ne', ↓reduceIte]
        exact tendsto_const_nhds.congr fun k => (one_pow k).symm
      · simp only [heq, ↓reduceIte]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (ha z) hm.le)
          ((div_lt_one hm).2 (lt_of_le_of_ne (hle z h0) heq))
  have hden : 0 < ∑ z, π₀ z * (if a z = m then 1 else 0) := by
    obtain ⟨z, hz0, hz⟩ := hex
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun z => π₀ z * (if a z = m then 1 else 0))
      (fun y _ => mul_nonneg (hπ y) (by split_ifs <;> norm_num)) (mem_univ z))
    simp only [hz, ↓reduceIte, mul_one]
    exact lt_of_le_of_ne (hπ z) (Ne.symm hz0)
  have hlim := (hterm y).div (tendsto_finsetSum univ fun z _ => hterm z) hden.ne'
  refine hlim.congr fun k => ?_
  change π₀ y * (a y / m) ^ k / ∑ z, π₀ z * (a z / m) ^ k = _
  rw [filterRounds_eq hπ hπ1 ha]
  have hmk : (0 : ℝ) < m ^ k := pow_pos hm k
  have e1 : π₀ y * (a y / m) ^ k = π₀ y * a y ^ k / m ^ k := by rw [div_pow]; ring
  have e2 : ∑ z, π₀ z * (a z / m) ^ k = (∑ z, π₀ z * a z ^ k) / m ^ k := by
    rw [sum_div]
    exact sum_congr rfl fun z _ => by rw [div_pow]; ring
  rw [e1, e2, div_div_div_cancel_right₀ hmk.ne']

/-- **After $k$ rounds of filtering with acceptance rates $a \ge 0$ from a policy $\pi_0$,
$\pi_k(y) = \pi_0(y)\, a(y)^k / \sum_z \pi_0(z)\, a(z)^k$; $\pi_k$ is a probability vector when
$\sum_y \pi_0(y)\, a(y) > 0$, and it tends to $\pi_0$ conditioned on the answers of $\pi_0$ of
largest rate $m$ when $m > 0$.** Let $Y$ be a finite set of answers, $\pi_0 : Y \to \mathbb{R}$ a
policy with $\pi_0(y) \ge 0$ and $\sum_y \pi_0(y) = 1$, and $a : Y \to \mathbb{R}$ acceptance rates
of a checker with $a(y) \ge 0$. One round replaces a policy $\pi$ by
$\pi(y)\, a(y) / \sum_z \pi(z)\, a(z)$, the zero function when the denominator is $0$, and $\pi_k$
is the policy after $k$ rounds from $\pi_0$. Then:

1. $\pi_k(y) = \pi_0(y)\, a(y)^k / \sum_{z} \pi_0(z)\, a(z)^k$ for every $k$ and $y$, a quotient by
   $0$ being $0$;
2. $\pi_k(y) \ge 0$ for every $k$ and $y$;
3. if $\sum_y \pi_0(y)\, a(y) > 0$, then $\sum_y \pi_k(y) = 1$ for every $k$;
4. if $m > 0$, $a(z) \le m$ for every $z$ with $\pi_0(z) \ne 0$, and $a(z) = m$ for some $z$ with
   $\pi_0(z) \ne 0$, then for every $y$, as $k \to \infty$, $\pi_k(y)$ tends to
   $\pi_0(y)\, \mathbf{1}\{a(y) = m\} / \sum_z \pi_0(z)\, \mathbf{1}\{a(z) = m\}$.

Source: for positive rates, item 1 is the closed form of iterated haploid selection with the
fitnesses $a$, and item 4, when a single answer of $\pi_0$ has the largest rate, is the fixation of
the fittest type: J. Felsenstein, *Theoretical Evolutionary Genetics*, December 2019, Sections II.2,
II.6, II.8 and VIII.2 (not read; unverified). Derived here: items 1 and 4 for rates $a \ge 0$ and a
largest rate that may be shared, and items 2 and 3, with their proofs. -/
theorem filterRounds_formula_and_limit {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y)
    (hπ1 : ∑ y, π₀ y = 1) (ha : ∀ y, 0 ≤ a y) :
    (∀ k y, filterRounds π₀ a k y = π₀ y * a y ^ k / ∑ z, π₀ z * a z ^ k) ∧
    (∀ k y, 0 ≤ filterRounds π₀ a k y) ∧
    (0 < ∑ y, π₀ y * a y → ∀ k, ∑ y, filterRounds π₀ a k y = 1) ∧
    ∀ m : ℝ, 0 < m → (∀ z, π₀ z ≠ 0 → a z ≤ m) → (∃ z, π₀ z ≠ 0 ∧ a z = m) → ∀ y,
      Tendsto (fun k => filterRounds π₀ a k y) atTop
        (𝓝 (π₀ y * (if a y = m then 1 else 0) / ∑ z, π₀ z * (if a z = m then 1 else 0))) := by
  refine ⟨filterRounds_eq hπ hπ1 ha, fun k y => ?_, fun hpos k => ?_,
    fun m hm hle hex y => tendsto_filterRounds hπ hπ1 ha hm hle hex y⟩
  · rw [filterRounds_eq hπ hπ1 ha]
    exact div_nonneg (mul_nonneg (hπ y) (pow_nonneg (ha y) k)) (norm_nonneg' hπ ha k)
  · simp only [filterRounds_eq hπ hπ1 ha, ← sum_div]
    exact div_self (norm_pos hπ ha hpos k).ne'

/-! ### The mean acceptance rate -/

-- Twice the variance identity: `∑∑ w_y w_z (a_y - a_z)² = 2 ((∑ w)(∑ w a²) - (∑ w a)²)`.
private lemma sum_sum_sq_sub (w a : Y → ℝ) :
    ∑ y, ∑ z, w y * w z * (a y - a z) ^ 2 =
      2 * ((∑ y, w y) * (∑ y, w y * a y ^ 2) - (∑ y, w y * a y) ^ 2) := by
  have key : (∑ y, w y) * (∑ y, w y * a y ^ 2) + (∑ y, w y * a y ^ 2) * (∑ y, w y) -
      2 * ((∑ y, w y * a y) * (∑ y, w y * a y)) = ∑ y, ∑ z, w y * w z * (a y - a z) ^ 2 := by
    rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [← key]
  ring

-- The mean acceptance rate after `k` rounds is `M_{k+1} / M_k` with `M_j = ∑ π₀ a^j`.
private lemma meanAcceptance_eq {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y) (hπ1 : ∑ y, π₀ y = 1)
    (ha : ∀ y, 0 ≤ a y) (k : ℕ) :
    meanAcceptance π₀ a k = (∑ y, π₀ y * a y ^ (k + 1)) / ∑ y, π₀ y * a y ^ k := by
  simp only [meanAcceptance, filterRounds_eq hπ hπ1 ha, div_mul_eq_mul_div, ← sum_div]
  congr 1
  exact sum_congr rfl fun y _ => by ring

-- A sum of nonnegative terms is positive exactly when one term is nonzero.
private lemma sum_pos_iff_exists_ne {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 < ∑ i ∈ s, f i ↔ ∃ i ∈ s, f i ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [sum_eq_zero hc] at h
    exact lt_irrefl 0 h
  · rintro ⟨i, hi, hne⟩
    exact lt_of_lt_of_le (lt_of_le_of_ne (hf i hi) (Ne.symm hne)) (single_le_sum hf hi)

/-- **With nonnegative acceptance rates, mean acceptance does not decrease and increases from $k$ to
$k+1$ exactly when the rates vary on the support at $k$.** Let $Y$ be a finite set of answers,
$\pi_0 : Y \to \mathbb{R}$ a policy with $\pi_0(y) \ge 0$ and $\sum_y \pi_0(y) = 1$, and $a : Y \to
\mathbb{R}$ acceptance rates of a checker with $a(y) \ge 0$. One round replaces a policy $\pi$ by
$\pi(y)\, a(y) / \sum_z \pi(z)\, a(z)$, the zero function when the denominator is $0$, and $\pi_k$
is the policy after $k$ rounds from $\pi_0$. Write $A_k = \sum_y \pi_k(y)\, a(y)$. Then:

1. $A_k \le A_l$ whenever $k \le l$;
2. for every $k$, $A_k < A_{k+1}$ exactly when there are answers $y$ and $z$ with $\pi_k(y) \ne 0$,
   $\pi_k(z) \ne 0$ and $a(y) \ne a(z)$.

Source: for positive rates, item 1 is the fact that the mean fitness does not decrease under haploid
selection, a consequence of the fundamental theorem of R. A. Fisher, *The Genetical Theory of
Natural Selection*, Clarendon Press, Oxford, 1930 (not read; unverified). Derived here: item 1 for
rates $a \ge 0$, and item 2, with their proofs. -/
theorem meanAcceptance_rounds {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y) (hπ1 : ∑ y, π₀ y = 1)
    (ha : ∀ y, 0 ≤ a y) :
    Monotone (meanAcceptance π₀ a) ∧
    ∀ k, (meanAcceptance π₀ a k < meanAcceptance π₀ a (k + 1) ↔
      ∃ y z, filterRounds π₀ a k y ≠ 0 ∧ filterRounds π₀ a k z ≠ 0 ∧ a y ≠ a z) := by
  -- the weights `w = π₀ a^k` and the sums `M_j`
  set M : ℕ → ℝ := fun j => ∑ y, π₀ y * a y ^ j with hM
  have hM0 : ∀ j, 0 ≤ M j := norm_nonneg' hπ ha
  have hmean : ∀ k, meanAcceptance π₀ a k = M (k + 1) / M k := meanAcceptance_eq hπ hπ1 ha
  -- `2 (M_k M_{k+2} - M_{k+1}²)` is a sum of nonnegative terms
  have hvar : ∀ k, 2 * (M k * M (k + 2) - M (k + 1) ^ 2) =
      ∑ y, ∑ z, (π₀ y * a y ^ k) * (π₀ z * a z ^ k) * (a y - a z) ^ 2 := by
    intro k
    rw [sum_sum_sq_sub]
    simp only [hM]
    congr 2
    · congr 1
      exact sum_congr rfl fun y _ => by ring
    · congr 1
      exact sum_congr rfl fun y _ => by ring
  have hvar0 : ∀ k, 0 ≤ ∑ y, ∑ z, (π₀ y * a y ^ k) * (π₀ z * a z ^ k) * (a y - a z) ^ 2 :=
    fun k => sum_nonneg fun y _ => sum_nonneg fun z _ => mul_nonneg (mul_nonneg
      (mul_nonneg (hπ y) (pow_nonneg (ha y) k)) (mul_nonneg (hπ z) (pow_nonneg (ha z) k)))
      (sq_nonneg _)
  -- a zero sum `M_k` forces a zero sum `M_{k+1}`
  have hzero : ∀ k, M k = 0 → M (k + 1) = 0 := by
    intro k hk
    have hk' := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hπ y)
      (pow_nonneg (ha y) k)).1 hk
    exact sum_eq_zero fun y hy => by
      rw [pow_succ, ← mul_assoc, hk' y hy, zero_mul]
  have hle : ∀ k, meanAcceptance π₀ a k ≤ meanAcceptance π₀ a (k + 1) := by
    intro k
    rw [hmean, hmean]
    rcases (hM0 k).eq_or_lt with h | h
    · rw [← h, hzero k h.symm]
      simp
    rcases (hM0 (k + 1)).eq_or_lt with h' | h'
    · rw [← h']
      simp
    rw [div_le_div_iff₀ h h']
    have := hvar k
    have := hvar0 k
    nlinarith
  refine ⟨monotone_nat_of_le_succ hle, fun k => ?_⟩
  have hfr : ∀ y, filterRounds π₀ a k y = π₀ y * a y ^ k / M k :=
    fun y => filterRounds_eq hπ hπ1 ha k y
  rw [hmean, hmean]
  rcases (hM0 k).eq_or_lt with h | h
  · -- no round survives
    rw [← h, hzero k h.symm]
    simp only [div_zero, lt_self_iff_false, false_iff]
    rintro ⟨y, -, hy, -⟩
    exact hy (by rw [hfr, ← h, div_zero])
  have hne : ∀ y, filterRounds π₀ a k y ≠ 0 ↔ π₀ y * a y ^ k ≠ 0 := fun y => by
    rw [hfr]
    exact ⟨fun h1 h2 => h1 (by rw [h2, zero_div]), fun h1 h2 =>
      h1 ((div_eq_zero_iff.1 h2).resolve_right h.ne')⟩
  rcases (hM0 (k + 1)).eq_or_lt with h' | h'
  · -- every answer of `π_k` has acceptance rate `0`
    rw [← h']
    simp only [zero_div, div_zero, lt_self_iff_false, false_iff]
    rintro ⟨y, z, hy, hz, hyz⟩
    have hk' := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hπ y)
      (pow_nonneg (ha y) (k + 1))).1 h'.symm
    have hy0 : a y = 0 := by
      have := hk' y (mem_univ y)
      rw [pow_succ, ← mul_assoc] at this
      exact (mul_eq_zero.1 this).resolve_left ((hne y).1 hy)
    have hz0 : a z = 0 := by
      have := hk' z (mem_univ z)
      rw [pow_succ, ← mul_assoc] at this
      exact (mul_eq_zero.1 this).resolve_left ((hne z).1 hz)
    exact hyz (hy0.trans hz0.symm)
  rw [div_lt_div_iff₀ h h']
  have hiff : M (k + 1) * M (k + 1) < M (k + 2) * M k ↔
      0 < ∑ y, ∑ z, (π₀ y * a y ^ k) * (π₀ z * a z ^ k) * (a y - a z) ^ 2 := by
    rw [← hvar k]
    constructor <;> intro <;> nlinarith
  rw [hiff, sum_pos_iff_exists_ne fun y _ => sum_nonneg fun z _ => mul_nonneg (mul_nonneg
    (mul_nonneg (hπ y) (pow_nonneg (ha y) k)) (mul_nonneg (hπ z) (pow_nonneg (ha z) k)))
    (sq_nonneg _)]
  constructor
  · rintro ⟨y, -, hy⟩
    have hy' : 0 < ∑ z, (π₀ y * a y ^ k) * (π₀ z * a z ^ k) * (a y - a z) ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun z _ => mul_nonneg (mul_nonneg
        (mul_nonneg (hπ y) (pow_nonneg (ha y) k)) (mul_nonneg (hπ z) (pow_nonneg (ha z) k)))
        (sq_nonneg _)) (Ne.symm hy)
    obtain ⟨z, -, hz⟩ := (sum_pos_iff_exists_ne fun z _ => mul_nonneg (mul_nonneg
      (mul_nonneg (hπ y) (pow_nonneg (ha y) k)) (mul_nonneg (hπ z) (pow_nonneg (ha z) k)))
      (sq_nonneg _)).1 hy'
    refine ⟨y, z, (hne y).2 fun h0 => hz (by rw [h0]; ring),
      (hne z).2 fun h0 => hz (by rw [h0]; ring), fun h0 => hz (by rw [h0]; ring)⟩
  · rintro ⟨y, z, hy, hz, hyz⟩
    refine ⟨y, mem_univ y, ?_⟩
    have hterm : (π₀ y * a y ^ k) * (π₀ z * a z ^ k) * (a y - a z) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero ((hne y).1 hy) ((hne z).1 hz)) (pow_ne_zero 2 (sub_ne_zero.2 hyz))
    have hpos : 0 < ∑ x, (π₀ y * a y ^ k) * (π₀ x * a x ^ k) * (a y - a x) ^ 2 :=
      (sum_pos_iff_exists_ne fun x _ => mul_nonneg (mul_nonneg
        (mul_nonneg (hπ y) (pow_nonneg (ha y) k)) (mul_nonneg (hπ x) (pow_nonneg (ha x) k)))
        (sq_nonneg _)).2 ⟨z, mem_univ z, hterm⟩
    exact hpos.ne'

/-! ### The success rate -/

/-- **After rounds of filtering with acceptance rates $a \ge 0$, the probability $\pi_k(R)$ of the
right answers tends to $0$ if every right answer of $\pi_0$ has a smaller rate than some wrong
answer of $\pi_0$; with rate $r$ on every right answer and $s$ on every wrong answer, $0 \le s < r$,
$\pi_k(R) = p r^k / (p r^k + (1 - p) s^k)$ with $p = \pi_0(R)$, the odds of being right, when they
are defined, are multiplied by $r/s$ at each round if $s > 0$, and $\pi_k(R)$ tends to $1$ when $p >
0$.** Let $Y$ be a finite set of answers, $\pi_0 : Y \to \mathbb{R}$ a policy with $\pi_0(y) \ge 0$
and $\sum_y \pi_0(y) = 1$, and $a : Y \to \mathbb{R}$ acceptance rates of a checker with $a(y) \ge
0$. One round replaces a policy $\pi$ by $\pi(y)\, a(y) / \sum_z \pi(z)\, a(z)$, the zero function
when the denominator is $0$, and $\pi_k$ is the policy after $k$ rounds from $\pi_0$. Let $R
\subseteq Y$ be the set of right answers, $\pi_k(R) = \sum_{y \in R} \pi_k(y)$ and $p = \pi_0(R)$.
Then:

1. if for every $y \in R$ with $\pi_0(y) \ne 0$ there is $z \notin R$ with $\pi_0(z) \ne 0$ and
   $a(y) < a(z)$, then $\pi_k(R)$ tends to $0$ as $k \to \infty$;
2. if $0 \le s < r$, $a(y) = r$ for every $y \in R$ and $a(y) = s$ for every $y \notin R$, then for
   every $k$, $\pi_k(R) = p r^k / (p r^k + (1 - p) s^k)$, a quotient by $0$ being $0$, and
   $\pi_{k+1}(R)\,(1 - \pi_k(R))\, s = \pi_k(R)\,(1 - \pi_{k+1}(R))\, r$; if moreover $p > 0$, then
   $\pi_k(R)$ tends to $1$ as $k \to \infty$.

Source: derived here. -/
theorem successRate_rounds (R : Finset Y) {π₀ a : Y → ℝ} (hπ : ∀ y, 0 ≤ π₀ y)
    (hπ1 : ∑ y, π₀ y = 1) (ha : ∀ y, 0 ≤ a y) :
    ((∀ y ∈ R, π₀ y ≠ 0 → ∃ z ∉ R, π₀ z ≠ 0 ∧ a y < a z) →
      Tendsto (fun k => ∑ y ∈ R, filterRounds π₀ a k y) atTop (𝓝 0)) ∧
    ∀ r s : ℝ, 0 ≤ s → s < r → (∀ y ∈ R, a y = r) → (∀ y ∉ R, a y = s) →
      (∀ k, ∑ y ∈ R, filterRounds π₀ a k y = (∑ y ∈ R, π₀ y) * r ^ k /
        ((∑ y ∈ R, π₀ y) * r ^ k + (1 - ∑ y ∈ R, π₀ y) * s ^ k)) ∧
      (∀ k, (∑ y ∈ R, filterRounds π₀ a (k + 1) y) * (1 - ∑ y ∈ R, filterRounds π₀ a k y) * s =
        (∑ y ∈ R, filterRounds π₀ a k y) * (1 - ∑ y ∈ R, filterRounds π₀ a (k + 1) y) * r) ∧
      (0 < ∑ y ∈ R, π₀ y →
        Tendsto (fun k => ∑ y ∈ R, filterRounds π₀ a k y) atTop (𝓝 1)) := by
  classical
  have hfr := filterRounds_eq hπ hπ1 ha
  refine ⟨fun hworse => ?_, fun r s hs hsr hR hW => ?_⟩
  · -- the right answers of `π₀`, if any, lose
    by_cases hnone : ∀ y ∈ R, π₀ y = 0
    · have h0 : ∀ k, ∑ y ∈ R, filterRounds π₀ a k y = 0 := fun k =>
        sum_eq_zero fun y hy => by rw [hfr, hnone y hy, zero_mul, zero_div]
      simp only [h0]
      exact tendsto_const_nhds
    push Not at hnone
    obtain ⟨y₀, hy₀R, hy₀⟩ := hnone
    obtain ⟨z₀, -, hz₀, hlt₀⟩ := hworse y₀ hy₀R hy₀
    set S := univ.filter (fun z => π₀ z ≠ 0) with hS
    have hSne : S.Nonempty := ⟨z₀, by simp [hS, hz₀]⟩
    set m := S.sup' hSne a with hm
    have hle : ∀ z, π₀ z ≠ 0 → a z ≤ m := fun z hz => le_sup' a (by simp [hS, hz])
    have hex : ∃ z, π₀ z ≠ 0 ∧ a z = m := by
      obtain ⟨z, hz, hzm⟩ := exists_mem_eq_sup' hSne a
      exact ⟨z, (mem_filter.1 hz).2, hzm.symm⟩
    have hmpos : 0 < m := lt_of_le_of_lt (ha y₀) (lt_of_lt_of_le hlt₀ (hle z₀ hz₀))
    have hlim : ∀ y ∈ R, Tendsto (fun k => filterRounds π₀ a k y) atTop (𝓝 0) := by
      intro y hy
      have h := tendsto_filterRounds hπ hπ1 ha hmpos hle hex y
      by_cases h0 : π₀ y = 0
      · simpa [h0] using h
      · obtain ⟨z, -, hz, hlt⟩ := hworse y hy h0
        have hne : a y ≠ m := (lt_of_lt_of_le hlt (hle z hz)).ne
        simpa [hne] using h
    simpa using tendsto_finsetSum R hlim
  -- a checker with two rates
  set p := ∑ y ∈ R, π₀ y with hp
  have hp0 : 0 ≤ p := sum_nonneg fun y _ => hπ y
  have hrpos : 0 < r := lt_of_le_of_lt hs hsr
  have hcomp : ∑ y ∈ Rᶜ, π₀ y = 1 - p := by
    have := sum_add_sum_compl R π₀
    linarith
  have hD : ∀ k, ∑ z, π₀ z * a z ^ k = p * r ^ k + (1 - p) * s ^ k := by
    intro k
    rw [← sum_add_sum_compl R, ← hcomp, hp, sum_mul, sum_mul]
    congr 1
    · exact sum_congr rfl fun y hy => by rw [hR y hy]
    · exact sum_congr rfl fun y hy => by rw [hW y (mem_compl.1 hy)]
  have hformula : ∀ k, ∑ y ∈ R, filterRounds π₀ a k y =
      p * r ^ k / (p * r ^ k + (1 - p) * s ^ k) := by
    intro k
    simp only [hfr, ← sum_div, hD]
    congr 1
    rw [hp, sum_mul]
    exact sum_congr rfl fun y hy => by rw [hR y hy]
  have hq0 : 0 ≤ 1 - p := by
    rw [← hcomp]
    exact sum_nonneg fun y _ => hπ y
  refine ⟨hformula, fun k => ?_, fun hppos => ?_⟩
  · rw [hformula, hformula]
    rcases hp0.eq_or_lt with h | h
    · rw [← h]
      simp
    have hD1 : 0 < p * r ^ k + (1 - p) * s ^ k :=
      add_pos_of_pos_of_nonneg (mul_pos h (pow_pos hrpos k)) (mul_nonneg hq0 (pow_nonneg hs k))
    have hD2 : 0 < p * r ^ (k + 1) + (1 - p) * s ^ (k + 1) :=
      add_pos_of_pos_of_nonneg (mul_pos h (pow_pos hrpos _)) (mul_nonneg hq0 (pow_nonneg hs _))
    field_simp
    ring
  · -- the odds grow like `(r / s)^k`
    have hrat : ∀ k : ℕ, p * r ^ k / (p * r ^ k + (1 - p) * s ^ k) =
        p / (p + (1 - p) * (s / r) ^ k) := by
      intro k
      have hrk : (0 : ℝ) < r ^ k := pow_pos hrpos k
      rw [div_pow]
      field_simp
    have hlim : Tendsto (fun k : ℕ => p / (p + (1 - p) * (s / r) ^ k)) atTop (𝓝 (p / (p + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hrpos.le)
          ((div_lt_one hrpos).2 hsr)).const_mul (1 - p))) (by linarith)
    rw [add_zero, div_self hppos.ne'] at hlim
    refine hlim.congr fun k => ?_
    rw [hformula, hrat]

/-! ### An example -/

/-- **Policy of the example with three answers.** The policy $(1/2, 1/100, 49/100)$ on the answers
$0$, $1$ and $2$; in the example the answer $0$ is the right one.

Source: introduced here. -/
noncomputable def threeAnswers : Fin 3 → ℝ := ![1 / 2, 1 / 100, 49 / 100]

/-- **Acceptance rates of the example with three answers.** The rates $(1/2, 1, 0)$: the checker
accepts the answer $0$ with probability $1/2$, the answer $1$ with probability $1$ and the answer
$2$ with probability $0$.

Source: introduced here. -/
noncomputable def threeRates : Fin 3 → ℝ := ![1 / 2, 1, 0]

-- The right answer after `k ≥ 1` rounds of the example.
private lemma three_formula (k : ℕ) (hk : 1 ≤ k) :
    filterRounds threeAnswers threeRates k 0 =
      (1 / 2) ^ (k + 1) / ((1 / 2) ^ (k + 1) + 1 / 100) := by
  have hπ : ∀ y, 0 ≤ threeAnswers y := fun y => by fin_cases y <;> norm_num [threeAnswers]
  have hπ1 : ∑ y, threeAnswers y = 1 := by
    simp [threeAnswers, Fin.sum_univ_three]
    norm_num
  have ha : ∀ y, 0 ≤ threeRates y := fun y => by fin_cases y <;> norm_num [threeRates]
  rw [filterRounds_eq hπ hπ1 ha, Fin.sum_univ_three]
  have h0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  simp only [threeAnswers, threeRates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, h0, mul_zero, add_zero,
    mul_one, pow_succ]
  ring

/-- **With three answers, $\pi_0 = (1/2, 1/100, 49/100)$ and acceptance rates $(1/2, 1, 0)$, the
probability of the right answer is $1/2$, then $25/26$, then $(1/2)^{k+1} / ((1/2)^{k+1} + 1/100)$
after $k \ge 1$ rounds, which decreases with $k$ and tends to $0$.** Take three answers, the first
right and the other two wrong, the policy $\pi_0 = (1/2, 1/100, 49/100)$ and a checker that accepts
the first answer with probability $1/2$, the second always and the third never. One round replaces a
policy $\pi$ by $\pi(y)\, a(y) / \sum_z \pi(z)\, a(z)$; write $q_k$ for the probability of the right
answer after $k$ rounds. Then:

1. $q_0 = 1/2$ and $q_1 = 25/26$;
2. $q_k = (1/2)^{k+1} / ((1/2)^{k+1} + 1/100)$ for every $k \ge 1$;
3. $q_{k+1} < q_k$ for every $k \ge 1$;
4. $q_k$ tends to $0$ as $k \to \infty$.

Source: derived here. -/
theorem up_once_then_down :
    filterRounds threeAnswers threeRates 0 0 = 1 / 2 ∧
    filterRounds threeAnswers threeRates 1 0 = 25 / 26 ∧
    (∀ k, 1 ≤ k → filterRounds threeAnswers threeRates k 0 =
      (1 / 2) ^ (k + 1) / ((1 / 2) ^ (k + 1) + 1 / 100)) ∧
    (∀ k, 1 ≤ k → filterRounds threeAnswers threeRates (k + 1) 0 <
      filterRounds threeAnswers threeRates k 0) ∧
    Tendsto (fun k => filterRounds threeAnswers threeRates k 0) atTop (𝓝 0) := by
  refine ⟨rfl, ?_, three_formula, fun k hk => ?_, ?_⟩
  · rw [three_formula 1 le_rfl]
    norm_num
  · rw [three_formula k hk, three_formula (k + 1) (by omega)]
    have hx : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ (1 / 2 : ℝ) (k + 1)]
    nlinarith [mul_pos hx (by norm_num : (0 : ℝ) < 1 / 100)]
  · have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) / ((1 / 2) ^ (k + 1) + 1 / 100))
        atTop (𝓝 (0 / (0 + 1 / 100))) := by
      have hp : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact hp.div (hp.add tendsto_const_nhds) (by norm_num)
    rw [zero_div] at hlim
    exact hlim.congr' (eventually_atTop.2 ⟨1, fun k hk => (three_formula k hk).symm⟩)

end Cslib.MachineLearning.RepeatedFiltering
