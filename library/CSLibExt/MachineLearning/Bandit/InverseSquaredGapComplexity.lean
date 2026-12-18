/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel

/-!
# Inverse-squared-gap complexity of best-arm identification

Consider a stochastic bandit with $K \ge 1$ arms whose means are $\mu_1, \dots, \mu_K$, with
largest mean $\mu^* = \max_i \mu_i$, and fix an arm $b$. The gap of an arm $i \ne b$ is
$\Delta_i = \mu^* - \mu_i$, and the gap of $b$ is the smallest of the other gaps,
$\Delta_b = \min_{i \ne b} \Delta_i$, or $0$ when $K = 1$. The inverse-squared-gap complexity is
$H_1 = \sum_{i=1}^K 1/\Delta_i^2$, in which a term with $\Delta_i = 0$ is $0$.

## Main results

* Every gap is nonnegative, and all the gaps are positive if and only if $K \ge 2$ and $b$ is the
  unique arm of largest mean.
* For $K \ge 2$, the gap of $b$ is the least gap of the other arms, and it is the gap of any arm
  whose mean is largest among the arms other than $b$.
* When no arm has a larger mean than $b$, $\Delta_i = \mu_b - \mu_i$ for every arm $i \ne b$.
* $H_1$ is $1/\Delta_b^2$ plus the sum of $1/(\mu^* - \mu_i)^2$ over the arms $i \ne b$. It is
  positive when $K \ge 2$ and $b$ is the unique arm of largest mean. For two arms, when no arm has a
  larger mean than $b$, $H_1 = 2/(\mu_1 - \mu_2)^2$, which is $0$ when the two means are equal.

## Conventions

The source assumes rewards in $[0, 1]$ and a unique arm $i^*$ of largest mean (Section 2, p. 2),
and defines the gaps and $H_1$ with $i^*$ in the role of $b$. The definitions allow any reward laws
on $\mathbb{R}$, any $K \ge 1$ and any arm $b$: then a gap can be $0$, and $1/0$ is read as $0$.
The mean of an arm is the integral of its reward law, read as $0$ when that law has no finite first
moment, so that the definitions make no moment assumption.

## References

* [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
  (Section 2, pp. 2–3)][audibert2010best]
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.BestArmIdentification

section General

variable {k : ℕ} [NeZero k] (ν : StochasticBandit k) (b : Fin k)

/-- **Smallest gap among the arms other than a reference arm.** Let $K \ge 1$, let $\nu$ be a
stochastic bandit with $K$ arms whose means are $\mu_1, \dots, \mu_K$, with largest mean
$\mu^* = \max_i \mu_i$, and let $b$ be an arm. This is the smallest gap
$\min_{i \ne b} (\mu^* - \mu_i)$ of the arms other than $b$, and $0$ when $b$ is the only arm
($K = 1$). The mean of an arm is the integral of its reward law, read as $0$ when that law has no
finite first moment.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 2, p. 2)][audibert2010best]. The source assumes rewards in $[0, 1]$ and a unique arm $i^*$
of largest mean, and defines this smallest gap with $i^*$ in the role of $b$; the definition allows
any reward laws on $\mathbb{R}$, any $K \ge 1$ and any arm $b$. -/
noncomputable def minGap : ℝ :=
  if h : (univ.erase b).Nonempty then (univ.erase b).inf' h fun i ↦ ν.maxMean - ν.mean i else 0

/-- **Gaps of the arms relative to a reference arm.** Let $K \ge 1$, let $\nu$ be a stochastic
bandit with $K$ arms whose means are $\mu_1, \dots, \mu_K$, with largest mean
$\mu^* = \max_i \mu_i$, and let $b$ be an arm. The gap of an arm $i \ne b$ is
$\Delta_i = \mu^* - \mu_i$, and the gap of $b$ is the smallest of the others,
$\Delta_b = \min_{i \ne b} \Delta_i$, which is $0$ when $b$ is the only arm ($K = 1$). The mean of
an arm is the integral of its reward law, read as $0$ when that law has no finite first moment.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 2, p. 2)][audibert2010best]. The source assumes rewards in $[0, 1]$ and a unique arm $i^*$
of largest mean, and defines the gaps with $i^*$ in the role of $b$; the definition allows any
reward laws on $\mathbb{R}$, any $K \ge 1$ and any arm $b$. -/
noncomputable def gap (i : Fin k) : ℝ :=
  if i = b then minGap ν b else ν.maxMean - ν.mean i

/-- **Inverse-squared-gap complexity of best-arm identification.** Let $K \ge 1$, let $\nu$ be a
stochastic bandit with $K$ arms whose means are $\mu_1, \dots, \mu_K$, with largest mean
$\mu^* = \max_i \mu_i$, and let $b$ be an arm. With the gaps $\Delta_i = \mu^* - \mu_i$ for
$i \ne b$ and $\Delta_b = \min_{i \ne b} \Delta_i$, where $\Delta_b = 0$ when $b$ is the only arm
($K = 1$), the complexity is

$$
H_1 = \sum_{i=1}^K \frac{1}{\Delta_i^2},
$$

in which a term with $\Delta_i = 0$ is read as $0$. The mean of an arm is the integral of its
reward law, read as $0$ when that law has no finite first moment.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 2, pp. 2–3)][audibert2010best]. The source assumes rewards in $[0, 1]$ and a unique arm
$i^*$ of largest mean (p. 2), and defines the gaps and $H_1$ with $i^*$ in the role of $b$; the
definition allows any reward laws on $\mathbb{R}$, any $K \ge 1$ and any arm $b$. -/
noncomputable def invSqGapComplexity : ℝ :=
  ∑ i, 1 / gap ν b i ^ 2

@[simp]
theorem gap_self : gap ν b b = minGap ν b :=
  ite_eq_left rfl

variable {b} in
@[simp]
theorem gap_of_ne {i : Fin k} (hi : i ≠ b) : gap ν b i = ν.maxMean - ν.mean i :=
  ite_eq_right hi

omit [NeZero k] in
private theorem erase_nonempty (hk : 2 ≤ k) : (univ.erase b).Nonempty := by
  rw [← card_pos, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
  omega

private theorem maxMean_eq_mean (hb : ∀ i, ν.mean i ≤ ν.mean b) : ν.maxMean = ν.mean b :=
  le_antisymm (sup'_le _ _ fun i _ ↦ hb i) (ν.mean_le_maxMean b)

theorem minGap_le_gap (i : Fin k) : minGap ν b ≤ gap ν b i := by
  by_cases hi : i = b
  · rw [hi, gap_self]
  · have hm : i ∈ univ.erase b := mem_erase.2 ⟨hi, mem_univ i⟩
    rw [gap_of_ne ν hi, minGap, dite_eq_left ⟨i, hm⟩]
    exact inf'_le _ hm

theorem gap_nonneg (i : Fin k) : 0 ≤ gap ν b i := by
  by_cases hi : i = b
  · rw [hi, gap_self, minGap]
    split_ifs with h
    · exact le_inf' h _ fun j _ ↦ sub_nonneg.2 (ν.mean_le_maxMean j)
    · exact le_rfl
  · rw [gap_of_ne ν hi]
    exact sub_nonneg.2 (ν.mean_le_maxMean i)

-- For `K ≥ 2`, the gap of `b` is the least of the gaps of the other arms.
theorem isLeast_minGap (hk : 2 ≤ k) : IsLeast (gap ν b '' {b}ᶜ) (minGap ν b) := by
  have hne := erase_nonempty b hk
  obtain ⟨j, hj, he⟩ := exists_mem_eq_inf' hne fun i ↦ ν.maxMean - ν.mean i
  have hjb : j ≠ b := (mem_erase.1 hj).1
  refine ⟨⟨j, Set.mem_compl_singleton_iff.2 hjb, ?_⟩, ?_⟩
  · rw [gap_of_ne ν hjb, minGap, dite_eq_left hne, he]
  · rintro _ ⟨i, -, rfl⟩
    exact minGap_le_gap ν b i

variable {b} in
-- The gap of `b` is the gap of any arm `j ≠ b` whose mean is largest among the arms other than
-- `b`.
theorem minGap_eq_gap_of_forall_mean_le {j : Fin k} (hj : j ≠ b)
    (h : ∀ i ≠ b, ν.mean i ≤ ν.mean j) : minGap ν b = gap ν b j := by
  refine le_antisymm (minGap_le_gap ν b j) ?_
  have hne : (univ.erase b).Nonempty := ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩
  rw [gap_of_ne ν hj, minGap, dite_eq_left hne]
  exact le_inf' hne _ fun i hi ↦ by linarith [h i (mem_erase.1 hi).1]

-- When no arm has a larger mean than `b`, the gap of an arm `i ≠ b` is `μ_b - μ_i`.
theorem gap_eq_mean_sub_mean (hb : ∀ i, ν.mean i ≤ ν.mean b) {i : Fin k} (hi : i ≠ b) :
    gap ν b i = ν.mean b - ν.mean i := by
  rw [gap_of_ne ν hi, maxMean_eq_mean ν b hb]

theorem gap_pos (hk : 2 ≤ k) (hb : ∀ i ≠ b, ν.mean i < ν.mean b) (i : Fin k) :
    0 < gap ν b i := by
  have hle : ∀ j, ν.mean j ≤ ν.mean b := fun j ↦ by
    by_cases hj : j = b
    · rw [hj]
    · exact (hb j hj).le
  have hgap : ∀ j ≠ b, 0 < gap ν b j := fun j hj ↦ by
    rw [gap_eq_mean_sub_mean ν b hle hj]
    exact sub_pos.2 (hb j hj)
  by_cases hi : i = b
  · obtain ⟨⟨j, hj, he⟩, -⟩ := isLeast_minGap ν b hk
    rw [hi, gap_self, ← he]
    exact hgap j hj
  · exact hgap i hi

/-- **Positive gaps and a unique best arm.** Let $K \ge 1$, let $\nu$ be a stochastic bandit with
$K$ arms whose means are $\mu_1, \dots, \mu_K$, with largest mean $\mu^* = \max_i \mu_i$, and let
$b$ be an arm. With the gaps $\Delta_i = \mu^* - \mu_i$ for $i \ne b$ and
$\Delta_b = \min_{i \ne b} \Delta_i$, where $\Delta_b = 0$ when $K = 1$, every gap is positive if
and only if $K \ge 2$ and $\mu_i < \mu_b$ for every arm $i \ne b$. The mean of an arm is the
integral of its reward law, read as $0$ when that law has no finite first moment.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 2, p. 2)][audibert2010best], which assumes rewards in $[0, 1]$ and a unique arm $i^*$ of
largest mean, and defines the gaps with $i^*$ in the role of $b$. Here the reward laws are any
probability measures on $\mathbb{R}$, and $b$ is any arm. The equivalence is derived here. -/
theorem forall_gap_pos_iff :
    (∀ i, 0 < gap ν b i) ↔ 2 ≤ k ∧ ∀ i ≠ b, ν.mean i < ν.mean b := by
  refine ⟨fun h ↦ ?_, fun h ↦ gap_pos ν b h.1 h.2⟩
  have hne : (univ.erase b).Nonempty := by
    by_contra hne
    have hb := h b
    rw [gap_self, minGap, dite_eq_right hne] at hb
    exact lt_irrefl 0 hb
  have hk : 2 ≤ k := by
    have hc := card_pos.2 hne
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨m, hm⟩ := ν.exists_mean_eq_maxMean
  have hmb : m = b := by
    by_contra hmb
    have hg := h m
    rw [gap_of_ne ν hmb, hm, sub_self] at hg
    exact lt_irrefl 0 hg
  refine ⟨hk, fun i hi ↦ ?_⟩
  have hg := h i
  rw [gap_of_ne ν hi, ← hm, hmb] at hg
  linarith

-- `H₁` is `1 / Δ_b²` plus the sum of `1 / (μ* - μ_i)²` over the arms `i ≠ b`.
theorem invSqGapComplexity_eq_add_sum :
    invSqGapComplexity ν b =
      1 / minGap ν b ^ 2 + ∑ i ∈ univ.erase b, 1 / (ν.maxMean - ν.mean i) ^ 2 := by
  rw [invSqGapComplexity, ← add_sum_erase _ _ (mem_univ b), gap_self]
  congr 1
  exact sum_congr rfl fun i hi ↦ by rw [gap_of_ne ν (mem_erase.1 hi).1]

theorem invSqGapComplexity_pos (hk : 2 ≤ k) (hb : ∀ i ≠ b, ν.mean i < ν.mean b) :
    0 < invSqGapComplexity ν b :=
  sum_pos (fun i _ ↦ by have := gap_pos ν b hk hb i; positivity) univ_nonempty

end General

-- For two arms, when no arm has a larger mean than `b`, `H₁ = 2 / (μ_0 - μ_1)²` in the numbering
-- from `0`; with equal means both sides are `0`.
theorem invSqGapComplexity_fin_two (ν : StochasticBandit 2) {b : Fin 2}
    (hb : ∀ i, ν.mean i ≤ ν.mean b) :
    invSqGapComplexity ν b = 2 / (ν.mean 0 - ν.mean 1) ^ 2 := by
  have key : ∀ j, j ≠ b → invSqGapComplexity ν b = 2 / (ν.mean b - ν.mean j) ^ 2 := by
    intro j hj
    have hall : ∀ i ≠ b, i = j := by
      intro i hi
      fin_cases b <;> fin_cases i <;> fin_cases j <;> simp_all
    have hmin := minGap_eq_gap_of_forall_mean_le ν hj fun i hi ↦ (hall i hi) ▸ le_rfl
    have hgap : ∀ i, gap ν b i = ν.mean b - ν.mean j := fun i ↦ by
      by_cases hi : i = b
      · rw [hi, gap_self, hmin, gap_eq_mean_sub_mean ν b hb hj]
      · rw [hall i hi, gap_eq_mean_sub_mean ν b hb hj]
    rw [invSqGapComplexity, Fin.sum_univ_two, hgap, hgap]
    ring
  by_cases h0 : b = 0
  · rw [key 1 (by rw [h0]; decide), h0]
  · have h1 : b = 1 := by fin_cases b <;> simp_all
    rw [key 0 (by rw [h1]; decide), h1]
    ring

end Cslib.MachineLearning.Bandit.BestArmIdentification
