/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Averaging the policy-gradient loss over the tokens of a group of answers

A policy draws a group of $G \ge 1$ independent answers $y_1, \dots, y_G$ from a law $\pi$ on
finitely many answers; answer $y$ has length $\ell(y)$ (its number of tokens), reward $r(y)$ and a
score vector $g(y)$, for example $\nabla \log \pi(y)$ for a softmax policy. With a fixed baseline
$b$, the token-averaged update is the sum of $(r(y_i) - b)g(y_i)$ over the answers divided by the
total length $\ell(y_1) + \dots + \ell(y_G)$. Which answers does this favor on average?

For $n = G - 1$, the token weight of a length $l$ is
$w_G(l) = G \, \mathbb{E}[1/(l + \ell(z_1) + \dots + \ell(z_{G-1}))]$, the expectation over $G - 1$
other independent answers $z_j$ of law $\pi$.

* `groupTokenWeight`: the token weight $w_G(l)$ for a group of $G = n + 1$ answers.
* `tokenMean_expected`: for a group of $G$ independent answers of law $\pi$ with
  $\sum_y \pi(y) = 1$ and a fixed baseline $b$, the expected update is
  $\sum_y \pi(y)(r(y) - b) w_G(\ell(y)) g(y)$.
* `tokenMean_expected_groupMean`: for a group of $G$ independent answers of law $\pi$ with
  $\sum_y \pi(y) = 1$, with the group mean of the rewards as baseline, the expected update is
  $\sum_y \pi(y) \mathbb{E}[(n r(y) - R)/(\ell(y) + S)] g(y)$, where $n = G - 1$ and $R$ and $S$ are
  the total reward and the total length of the other $n$ answers.
* `groupTokenWeight_spec`: for a law $\pi$, lengths at least $m > 0$ and $0 < l_1 < l_2$:
  $w_1(l) = 1/l$; $0 < w_G(l_2) < w_G(l_1)$;
  $w_G(l_1)/w_G(l_2) \le (l_2 + (G - 1)m)/(l_1 + (G - 1)m)$, a ratio below $l_2/l_1$ for $G \ge 2$;
  and $w_G(l_1)/w_G(l_2) \to 1$ as $G \to \infty$.
* `microBatch_expected`: for a law $\pi$, finitely many micro-batches, at least one, of $G$
  independent answers each, and a fixed baseline $b$, the mean over the micro-batches of their
  token means has the expected update of one group of $G$ answers.

**Reading.** For independent answers of a law $\pi$ with lengths at least $m > 0$, compared at
lengths $0 < l_1 < l_2$, and a fixed baseline, averaging the loss over each answer ($G = 1$) gives
each answer the weight $1/\ell(y)$; averaging it over all the tokens of a group of $G$ answers gives
the weight $w_G(\ell(y))$, which still decreases with the length, by a ratio at most
$(l_2 + (G - 1)m)/(l_1 + (G - 1)m)$ for lengths at least $m > 0$, a ratio that tends to $1$ as $G$
grows; averaging it over the tokens of each micro-batch of $G$ answers and then over the
micro-batches gives the weight $w_G$ of the micro-batch size. For $g(y) = \nabla \log \pi(y)$ this
is the expected score update $\sum_y \pi(y)(r(y) - b)w_G(\ell(y))g(y)$, with $w_G$ taken at the
current law $\pi$. For two lengths $1$ and $100$ taken with probability $1/2$ each and $G = 2$, a
short answer weighs $10300/301 \approx 34.2$ times as much as a long one.

## References

* Q. Yu et al., *DAPO: An Open-Source LLM Reinforcement Learning System at Scale*, preprint,
  2025.
* Z. Liu, C. Chen, W. Li, P. Qi, T. Pang, C. Du, W. S. Lee and M. Lin, *Understanding
  R1-Zero-Like Training: A Critical Perspective*, preprint, 2025.
* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and
  D. Guo, *DeepSeekMath: Pushing the limits of mathematical reasoning in open language models*,
  arXiv:2402.03300, 2024.
-/

@[expose] public section

open Finset Filter Topology
open MathlibExt.Probability.FiniteProbability (expectation)

namespace Cslib.MachineLearning.VerifiableRewards

variable {Y : Type*} [Fintype Y] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Token weight of a length in a group.** For real weights $\pi(y)$ on finitely many answers with
lengths $\ell(y)$, a number $n$ of other answers and a length $l$, the token weight is
$w_{n+1}(l) = (n + 1) \sum_{z} \pi(z_1) \cdots \pi(z_n) / (l + \ell(z_1) + \dots + \ell(z_n))$,
the sum over the tuples $z$ of $n$ answers; for $\pi \ge 0$ with $\sum_y \pi(y) = 1$ it is $n + 1$
times the mean of $1/(l + \ell(z_1) + \dots + \ell(z_n))$ over $n$ independent answers of law
$\pi$. A total length $0$ gives the term $0$, by the convention $x / 0 = 0$.

Source: introduced here, as notation. -/
noncomputable def groupTokenWeight (n : ℕ) (π ℓ : Y → ℝ) (l : ℝ) : ℝ :=
  (n + 1) * expectation (fun zs : Fin n → Y => ∏ j, π (zs j)) fun zs => 1 / (l + ∑ j, ℓ (zs j))

-- Splitting a sum over groups at each of its answers: the answer and the others.
private lemma sum_tuple_split (n : ℕ) (π : Y → ℝ) (F : Y → (Fin n → Y) → E) :
    ∑ ys : Fin (n + 1) → Y, (∏ t, π (ys t)) • ∑ t, F (ys t) (fun k => ys (t.succAbove k)) =
      ((n : ℝ) + 1) • ∑ y, ∑ zs : Fin n → Y, (π y * ∏ j, π (zs j)) • F y zs := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have h : ∀ t : Fin (n + 1), ∑ ys : Fin (n + 1) → Y,
      (∏ j, π (ys j)) • F (ys t) (fun k => ys (t.succAbove k)) =
        ∑ y, ∑ zs : Fin n → Y, (π y * ∏ j, π (zs j)) • F y zs := by
    intro t
    rw [← (Fin.insertNthEquiv (fun _ => Y) t).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun zs _ => ?_
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Fin.prod_univ_succAbove _ t]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  simp only [Finset.smul_sum]

/-- **For $G \ge 1$ independent answers of law $\pi$ and a fixed baseline, the expected
token-averaged update weighs each answer by $w_G(\ell(y))$.** Let $\pi$, $\ell$, $r$ be real
functions on finitely many answers, $b$ a real baseline, $g$ scores in a real vector space and
$G = n + 1$. Then
$$\sum_{y_1, \dots, y_G} \pi(y_1) \cdots \pi(y_G) \sum_i \frac{r(y_i) - b}{\ell(y_1) + \dots +
\ell(y_G)} \, g(y_i) = \sum_y \pi(y) (r(y) - b) \, w_G(\ell(y)) \, g(y).$$ For independent answers
of law $\pi$, that is $\pi \ge 0$ with $\sum_y \pi(y) = 1$, the left side is the expected
token-averaged update. A total length $0$ gives the term $0$, by the convention $x / 0 = 0$.

Source: the sum over the answers divided by the total number of tokens is the normalization of Q. Yu
et al., *DAPO: An Open-Source LLM Reinforcement Learning System at Scale*, preprint, 2025. Derived
here: the weight $w_G$. With $G = 1$ it is $1/\ell(y)$, the normalization of each answer by its
length discussed by Z. Liu, C. Chen, W. Li, P. Qi, T. Pang, C. Du, W. S. Lee and M. Lin,
*Understanding R1-Zero-Like Training: A Critical Perspective*, preprint, 2025. -/
theorem tokenMean_expected (n : ℕ) (π ℓ r : Y → ℝ) (b : ℝ) (g : Y → E) :
    ∑ ys : Fin (n + 1) → Y, (∏ t, π (ys t)) •
        ∑ t, ((r (ys t) - b) / ∑ j, ℓ (ys j)) • g (ys t) =
      ∑ y, (π y * (r y - b) * groupTokenWeight n π ℓ (ℓ y)) • g y := by
  have key : ∀ ys : Fin (n + 1) → Y, ∑ t, ((r (ys t) - b) / ∑ j, ℓ (ys j)) • g (ys t) =
      ∑ t, (fun y (zs : Fin n → Y) => ((r y - b) / (ℓ y + ∑ k, ℓ (zs k))) • g y) (ys t)
        (fun k => ys (t.succAbove k)) := fun ys =>
    Finset.sum_congr rfl fun t _ => by rw [Fin.sum_univ_succAbove (fun j => ℓ (ys j)) t]
  rw [Finset.sum_congr rfl fun ys _ => by rw [key ys]]
  refine (sum_tuple_split n π
    (fun y (zs : Fin n → Y) => ((r y - b) / (ℓ y + ∑ k, ℓ (zs k))) • g y)).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  unfold groupTokenWeight expectation
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun zs _ => by ring

/-- **For $G = n + 1$ independent answers of law $\pi$ and the group mean of the rewards as
baseline, the expected token-averaged update weighs each answer by a mean over the $n$ other
answers.** Let $\pi$, $\ell$, $r$ be real functions on finitely many answers, $g$ scores in a real
vector space and $G = n + 1$. Write $\bar r = (r(y_1) + \dots + r(y_G))/G$ and take $x/0 = 0$. With
the advantage $r(y_i) - \bar r$, not divided by the standard deviation of the rewards,
$$\sum_{y_1, \dots, y_G} \pi(y_1) \cdots \pi(y_G) \sum_i \frac{r(y_i) - \bar r}{\ell(y_1) + \dots +
\ell(y_G)} \, g(y_i) = \sum_y \pi(y) \sum_{z} \pi(z_1) \cdots \pi(z_n)
\frac{n\, r(y) - r(z_1) - \dots - r(z_n)}{\ell(y) + \ell(z_1) + \dots + \ell(z_n)} \, g(y),$$
the inner sum over the tuples $z$ of $n$ answers. For independent answers of law $\pi$, that is
$\pi \ge 0$ with $\sum_y \pi(y) = 1$, the left side is the expected update.

Source: the group mean as baseline is that of Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H.
Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the limits of mathematical
reasoning in open language models*, arXiv:2402.03300, 2024, where the advantage is also divided by
the standard deviation of the rewards. Derived here: the identity. -/
theorem tokenMean_expected_groupMean (n : ℕ) (π ℓ r : Y → ℝ) (g : Y → E) :
    ∑ ys : Fin (n + 1) → Y, (∏ t, π (ys t)) •
        ∑ t, ((r (ys t) - MathlibExt.Probability.FiniteProbability.sampleMean
          (fun j : Fin (n + 1) => r (ys j))) / ∑ j, ℓ (ys j)) • g (ys t) =
      ∑ y, (π y * ∑ zs : Fin n → Y, (∏ j, π (zs j)) *
        ((n * r y - ∑ j, r (zs j)) / (ℓ y + ∑ j, ℓ (zs j)))) • g y := by
  simp only [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  have key : ∀ ys : Fin (n + 1) → Y,
      ∑ t, ((r (ys t) - (∑ j, r (ys j)) / (n + 1)) / ∑ j, ℓ (ys j)) • g (ys t) =
      ∑ t, (fun y (zs : Fin n → Y) => ((r y - (r y + ∑ k, r (zs k)) / (n + 1)) /
        (ℓ y + ∑ k, ℓ (zs k))) • g y) (ys t) (fun k => ys (t.succAbove k)) := fun ys =>
    Finset.sum_congr rfl fun t _ => by
      rw [Fin.sum_univ_succAbove (fun j => ℓ (ys j)) t,
        Fin.sum_univ_succAbove (fun j => r (ys j)) t]
  rw [Finset.sum_congr rfl fun ys _ => by rw [key ys]]
  refine (sum_tuple_split n π (fun y (zs : Fin n → Y) => ((r y - (r y + ∑ k, r (zs k)) / (n + 1)) /
    (ℓ y + ∑ k, ℓ (zs k))) • g y)).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun zs _ => ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

-- The weight of a group of other answers, its total length and the weight as a sum.
private lemma weight_eq (n : ℕ) (π ℓ : Y → ℝ) (l : ℝ) :
    groupTokenWeight n π ℓ l =
      (n + 1) * ∑ zs : Fin n → Y, (∏ j, π (zs j)) * (1 / (l + ∑ j, ℓ (zs j))) :=
  rfl

-- Facts on the weight for one group size: positivity, strict decrease and the ratio bound.
private lemma weight_facts {π ℓ : Y → ℝ} (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1)
    {m : ℝ} (hm : 0 < m) (hℓ : ∀ y, m ≤ ℓ y) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl : l₁ < l₂) (n : ℕ) :
    0 < groupTokenWeight n π ℓ l₂ ∧ groupTokenWeight n π ℓ l₂ < groupTokenWeight n π ℓ l₁ ∧
      groupTokenWeight n π ℓ l₁ / groupTokenWeight n π ℓ l₂ ≤ (l₂ + n * m) / (l₁ + n * m) := by
  set p : (Fin n → Y) → ℝ := fun zs => ∏ j, π (zs j) with hp
  have hp0 : ∀ zs, 0 ≤ p zs := fun zs => Finset.prod_nonneg fun j _ => hπ0 _
  have hp1 : ∑ zs, p zs = 1 := MathlibExt.Probability.FiniteProbability.sum_pi_prod_eq_one hπ1
  obtain ⟨z₀, hz₀⟩ : ∃ zs, 0 < p zs := by
    by_contra h
    push Not at h
    have : ∑ zs, p zs = 0 := Finset.sum_eq_zero fun zs _ => le_antisymm (h zs) (hp0 zs)
    linarith
  have hS : ∀ zs : Fin n → Y, n * m ≤ ∑ j, ℓ (zs j) := fun zs => by
    calc (n : ℝ) * m = ∑ _j : Fin n, m := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hℓ _
  have hnm : 0 ≤ (n : ℝ) * m := by positivity
  have hX₂ : ∀ zs : Fin n → Y, 0 < 1 / (l₂ + ∑ j, ℓ (zs j)) := fun zs => by
    have := hS zs; exact one_div_pos.2 (by linarith)
  have hX : ∀ zs : Fin n → Y, 1 / (l₂ + ∑ j, ℓ (zs j)) < 1 / (l₁ + ∑ j, ℓ (zs j)) := fun zs => by
    have := hS zs
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hc : ∀ zs : Fin n → Y, 1 / (l₁ + ∑ j, ℓ (zs j)) ≤
      (l₂ + n * m) / (l₁ + n * m) * (1 / (l₂ + ∑ j, ℓ (zs j))) := fun zs => by
    have := hS zs
    have h1 : 0 < l₁ + n * m := by linarith
    have h2 : 0 < l₂ + ∑ j, ℓ (zs j) := by linarith
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) (mul_pos h1 h2)]
    nlinarith
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hpos : 0 < ∑ zs : Fin n → Y, p zs * (1 / (l₂ + ∑ j, ℓ (zs j))) :=
    Finset.sum_pos' (fun zs _ => mul_nonneg (hp0 zs) (hX₂ zs).le)
      ⟨z₀, mem_univ _, mul_pos hz₀ (hX₂ z₀)⟩
  have hlt : ∑ zs : Fin n → Y, p zs * (1 / (l₂ + ∑ j, ℓ (zs j))) <
      ∑ zs : Fin n → Y, p zs * (1 / (l₁ + ∑ j, ℓ (zs j))) :=
    Finset.sum_lt_sum (fun zs _ => mul_le_mul_of_nonneg_left (hX zs).le (hp0 zs))
      ⟨z₀, mem_univ _, mul_lt_mul_of_pos_left (hX z₀) hz₀⟩
  have hle : ∑ zs : Fin n → Y, p zs * (1 / (l₁ + ∑ j, ℓ (zs j))) ≤
      (l₂ + n * m) / (l₁ + n * m) * ∑ zs : Fin n → Y, p zs * (1 / (l₂ + ∑ j, ℓ (zs j))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun zs _ => by
      have := mul_le_mul_of_nonneg_left (hc zs) (hp0 zs)
      linarith
  rw [weight_eq, weight_eq]
  refine ⟨mul_pos hn1 hpos, mul_lt_mul_of_pos_left hlt hn1, ?_⟩
  rw [mul_div_mul_left _ _ hn1.ne', div_le_iff₀ hpos]
  exact hle

/-- **For a law $\pi$, group sizes $G \ge 1$, lengths at least $m > 0$ and $0 < l_1 < l_2$, the
token weight decreases strictly from $l_1$ to $l_2$, by a ratio $w_G(l_1)/w_G(l_2)$ at most
$(l_2 + (G - 1)m)/(l_1 + (G - 1)m)$, and that ratio tends to $1$ as $G$ grows.** Let $G \ge 1$,
$\pi \ge 0$ with $\sum_y \pi(y) = 1$, lengths $\ell(y) \ge m > 0$ and $0 < l_1 < l_2$; in the first
item $1/0 = 0$. Then:
1. $w_1(l) = 1/l$ for every $l$;
2. $0 < w_G(l_2) < w_G(l_1)$ for every $G \ge 1$;
3. $w_G(l_1)/w_G(l_2) \le (l_2 + (G - 1)m)/(l_1 + (G - 1)m)$ for every $G \ge 1$;
4. $w_G(l_1)/w_G(l_2) < l_2/l_1$ for $G \ge 2$;
5. $w_G(l_1)/w_G(l_2) \to 1$ as $G \to \infty$.

Source: derived here. -/
theorem groupTokenWeight_spec {π ℓ : Y → ℝ} (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1)
    {m : ℝ} (hm : 0 < m) (hℓ : ∀ y, m ≤ ℓ y) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl : l₁ < l₂) :
    (∀ l, groupTokenWeight 0 π ℓ l = 1 / l) ∧
    (∀ n, 0 < groupTokenWeight n π ℓ l₂ ∧ groupTokenWeight n π ℓ l₂ < groupTokenWeight n π ℓ l₁) ∧
    (∀ n, groupTokenWeight n π ℓ l₁ / groupTokenWeight n π ℓ l₂ ≤ (l₂ + n * m) / (l₁ + n * m)) ∧
    (∀ n, 1 ≤ n → groupTokenWeight n π ℓ l₁ / groupTokenWeight n π ℓ l₂ < l₂ / l₁) ∧
    Tendsto (fun n => groupTokenWeight n π ℓ l₁ / groupTokenWeight n π ℓ l₂) atTop (𝓝 1) := by
  have hF := weight_facts hπ0 hπ1 hm hℓ hl₁ hl
  refine ⟨fun l => by simp [weight_eq], fun n => ⟨(hF n).1, (hF n).2.1⟩, fun n => (hF n).2.2,
    fun n hn => ?_, ?_⟩
  · refine lt_of_le_of_lt (hF n).2.2 ?_
    have hnm : 0 < (n : ℝ) * m := mul_pos (by exact_mod_cast hn) hm
    rw [div_lt_div_iff₀ (by positivity) hl₁]
    nlinarith
  · -- squeeze between `1` and `(l₂ + n m) / (l₁ + n m)`
    have hup : Tendsto (fun n : ℕ => (l₂ + n * m) / (l₁ + n * m)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => l₁ + n * m) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hm)
      have h2 : Tendsto (fun n : ℕ => (l₂ - l₁) / (l₁ + n * m)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      have h3 := h2.const_add 1
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards with n
      have : 0 < l₁ + n * m := by positivity
      field_simp
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
      (fun n => (hF n).2.2)
    rw [le_div_iff₀ (hF n).1, one_mul]
    exact (hF n).2.1.le

/-- **For finitely many micro-batches, at least one, of $G \ge 1$ answers each, all answers
independent of law $\pi$, and a fixed baseline, the expected mean of their token-averaged updates
weighs each answer by $w_G(\ell(y))$.** Let $\pi$ satisfy $\sum_y \pi(y) = 1$, let finitely many
micro-batches, at least one, each hold $G = n + 1$ answers, and let $b$ be a fixed baseline. Then
the sum over all micro-batch contents, weighted by the products of $\pi$, of the mean over the
micro-batches of their token means is $\sum_y \pi(y)(r(y) - b) w_G(\ell(y)) g(y)$. For $\pi \ge 0$,
with all the answers independent of law $\pi$, this is the expected mean of the token means, equal
to the expected update of one group of $G$ answers.

Source: derived here. -/
theorem microBatch_expected {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {π : Y → ℝ}
    (hπ1 : ∑ y, π y = 1) (n : ℕ) (ℓ r : Y → ℝ) (b : ℝ) (g : Y → E) :
    ∑ bs : ι → Fin (n + 1) → Y, (∏ k, ∏ t, π (bs k t)) •
        ((1 / (Fintype.card ι : ℝ)) •
          ∑ k, ∑ t, ((r (bs k t) - b) / ∑ j, ℓ (bs k j)) • g (bs k t)) =
      ∑ y, (π y * (r y - b) * groupTokenWeight n π ℓ (ℓ y)) • g y := by
  set T : (Fin (n + 1) → Y) → E :=
    fun bb => ∑ t, ((r (bb t) - b) / ∑ j, ℓ (bb j)) • g (bb t) with hT
  have hP : ∑ bb : Fin (n + 1) → Y, ∏ t, π (bb t) = 1 :=
    MathlibExt.Probability.FiniteProbability.sum_pi_prod_eq_one hπ1
  -- the marginal weights of one micro-batch are the product weights of one group
  have hmarg : ∀ k : ι, ∑ bs : ι → Fin (n + 1) → Y, (∏ k', ∏ t, π (bs k' t)) • T (bs k) =
      ∑ bb : Fin (n + 1) → Y, (∏ t, π (bb t)) • T bb := by
    intro k
    rw [← (Equiv.funSplitAt k (Fin (n + 1) → Y)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bb _ => ?_
    have hprod : ∀ rest : {j // j ≠ k} → Fin (n + 1) → Y,
        ∏ k', ∏ t, π ((Equiv.funSplitAt k (Fin (n + 1) → Y)).symm (bb, rest) k' t) =
          (∏ t, π (bb t)) * ∏ j : {j // j ≠ k}, ∏ t, π (rest j t) := by
      intro rest
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
      congr 1
      · simp [Equiv.funSplitAt, Equiv.piSplitAt]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]
    have hval : ∀ rest : {j // j ≠ k} → Fin (n + 1) → Y,
        (Equiv.funSplitAt k (Fin (n + 1) → Y)).symm (bb, rest) k = bb := by
      intro rest; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    simp only [hprod, hval, mul_comm (∏ t, π (bb t)), ← smul_smul, ← Finset.sum_smul]
    rw [MathlibExt.Probability.FiniteProbability.sum_pi_prod_eq_one hP, one_smul]
  have hK : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc ∑ bs : ι → Fin (n + 1) → Y, (∏ k, ∏ t, π (bs k t)) •
        ((1 / (Fintype.card ι : ℝ)) • ∑ k, T (bs k))
      = (1 / (Fintype.card ι : ℝ)) • ∑ k, ∑ bs : ι → Fin (n + 1) → Y,
          (∏ k', ∏ t, π (bs k' t)) • T (bs k) := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun bs _ => ?_
        rw [smul_comm, Finset.smul_sum]
    _ = ∑ bb : Fin (n + 1) → Y, (∏ t, π (bb t)) • T bb := by
        rw [Finset.sum_congr rfl fun k _ => hmarg k, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hK, one_smul]
    _ = _ := tokenMean_expected n π ℓ r b g

end Cslib.MachineLearning.VerifiableRewards
