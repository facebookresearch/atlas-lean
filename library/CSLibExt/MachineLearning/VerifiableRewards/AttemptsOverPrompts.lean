/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.MeanInequalities

/-!
# Splitting attempts over several prompts

A question can be attempted with several prompts, for instance hints or concepts, each of which
gives right answers with its own probability $p_j$. All attempts are independent, including across
prompts. If $k = M n$ attempts are split over $M \ge 1$ prompts with rates in $[0, 1)$, $n$ attempts
each, some attempt is right with probability
$1 - \prod_j (1 - p_j)^n = 1 - (1 - p_{\mathrm{eff}})^{M n}$, where the effective rate
$p_{\mathrm{eff}} = 1 - (\prod_j (1 - p_j))^{1/M}$ lies between the mean rate and the largest one.
For $n \ge 1$, splitting beats $k$ attempts with one prompt of rate $p_0 \in [0, 1)$ exactly when
the mean yield $\frac{1}{M} \sum_j \lambda(p_j)$ exceeds $\lambda(p_0)$, where $\lambda(p) =
-\log(1 - p)$, and spreading the same number of attempts over one more prompt, $n' \ge 1$ each with
$M n = (M + 1) n'$, helps exactly when the yield of the new prompt exceeds the mean yield of the
others.

To estimate the success of $n$ attempts per prompt from $b \ge n$ attempts per prompt, the
stratified estimate $1 - \prod_j \bigl(\binom{b - S_j}{n} / \binom{b}{n}\bigr)$, with $S_j$ the
number of right attempts with the prompt $j$, is unbiased for rates in $[0, 1]$, while the mean of
the pooled estimate $1 - \binom{M b - S}{M n} / \binom{M b}{M n}$, with $S = \sum_j S_j$, is at most
the success, and equal to it when all the rates are equal. For instance, with two prompts of rates
$0$ and $1/2$, $n = 1$ and $b = 2$, the success is $1/2$, the stratified estimate has mean $1/2$ and
the pooled one $11/24$.

## Results

* `effective_rate`: the success of $n$ attempts with each of $M$ prompts is that of $M n$ attempts
  at the effective rate; the effective rate lies between the mean rate and the largest rate; the
  comparisons with one prompt and with one more prompt, through the yields.
* `attempts_over_prompts`: in the model of $b$ independent attempts with each prompt, with rates in
  $[0, 1]$ and $n \le b$, the mean of the stratified estimate is the success of $n$ attempts with
  each prompt; the mean of the pooled estimate is one minus the average over the $M n$-subsets of
  the attempts of the probability that all of them are wrong, at most that success, and equal to it
  when all the rates are equal.

## Implementation notes

The outcome of the attempts is `ω : Fin M × Fin b → Bool`, where `ω (j, l) = true` says that the
`l`-th attempt with the prompt `j` is right; `attemptWeight p ω` is its probability, and the mean
of a function `f` of the outcome is `expectation (attemptWeight p) f`. The pass@k of a rate and the
pass@k estimator are `passAtK` and `passAtKEstimator`. The stratified and pooled estimates are
`stratified b n` and `pooled b n`, the yield is `yield`, and the effective rate is `effectiveRate`.

The number of $k$-subsets of the wrong attempts, $\binom{\#\mathrm{wrong}}{k}$, is a
sum over the $k$-subsets $J$ of the attempts of the indicator that all of $J$ is wrong, and this
indicator has mean $\prod_{i \in J} (1 - p_i)$ by independence. This gives both estimates. For the
pooled one, the inequality of the arithmetic and geometric means over the $\binom{M b}{M n}$
subsets, in each of which an attempt lies in the fraction $n / b$ of them, gives the bound. The
comparisons take logarithms.

## References

* [I. Labiad, M. Kowalski, M. Schoenauer, R. Munos and J. Kempe, *Beyond Repeated
Sampling: Learning Search Policies for LLM Reasoning*, arXiv:2609.26704v1, 2026 (read:
Appendix A)][labiad2026search]
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.AttemptsOverPrompts

open Finset
open MathlibExt.Probability.FiniteProbability (expectation expectation_const expectation_sub)

/-! ### Products of independent attempts -/

-- A product of independent attempts, right with the probabilities `p i`: the mean of a product
-- of factors, each of which is `1` or the indicator of a wrong attempt.
private lemma sum_weight_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] :
    ∑ ω : ι → Bool, (∏ i, if ω i then p i else 1 - p i) *
      ∏ i, (if P i then (if ω i = false then 1 else 0) else 1) =
        ∏ i, if P i then 1 - p i else 1 := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (r : Bool) => (if r then p i else 1 - p i) *
    (if P i then (if r = false then 1 else 0) else 1))]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : P i <;> simp [h]

-- The total mass of independent attempts is `1`.
private lemma sum_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ ω : ι → Bool, ∏ i, (if ω i then p i else 1 - p i) = 1 := by
  have h := sum_weight_prod p (fun _ => False)
  simpa using h

-- The number of `k`-subsets of the wrong attempts, as a sum over the `k`-subsets of attempts.
private lemma choose_card_wrong {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → Bool) (k : ℕ) :
    (((univ.filter fun i => ω i = false).card.choose k : ℕ) : ℝ) =
      ∑ J ∈ powersetCard k univ, ∏ i, (if i ∈ J then (if ω i = false then 1 else 0) else 1) := by
  set s := univ.filter fun i => ω i = false with hs
  have hset : powersetCard k s = (powersetCard k univ).filter (· ⊆ s) := by
    ext J
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  rw [← card_powersetCard, hset, natCast_card_filter]
  refine sum_congr rfl fun J _ => ?_
  rw [Fintype.prod_ite_mem, prod_boole]
  congr 1
  simp only [hs, subset_iff, mem_filter, mem_univ, true_and]

-- The mean number of `k`-subsets of the wrong attempts: `∑ J, ∏ i ∈ J, (1 - p i)`.
private lemma sum_weight_choose {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (k : ℕ) :
    ∑ ω : ι → Bool, (∏ i, if ω i then p i else 1 - p i) *
      (((univ.filter fun i => ω i = false).card.choose k : ℕ) : ℝ) =
        ∑ J ∈ powersetCard k univ, ∏ i ∈ J, (1 - p i) := by
  simp_rw [choose_card_wrong, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_weight_prod p (· ∈ J), Fintype.prod_ite_mem]

/-! ### Subsets and the inequality of the means -/

-- The `(k + 1)`-subsets that contain a given element are as many as the `k`-subsets of the others.
private lemma card_filter_mem_powersetCard {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (k : ℕ) : ((powersetCard (k + 1) (univ : Finset ι)).filter (i ∈ ·)).card =
      (Fintype.card ι - 1).choose k := by
  rw [← card_univ, ← card_erase_of_mem (mem_univ i), ← card_powersetCard]
  refine card_bij' (fun J _ => J.erase i) (fun K _ => insert i K) (fun J hJ => ?_) (fun K hK => ?_)
    (fun J hJ => ?_) (fun K hK => ?_)
  · rw [mem_filter, mem_powersetCard] at hJ
    rw [mem_powersetCard, card_erase_of_mem hJ.2, hJ.1.2]
    exact ⟨erase_subset_erase i hJ.1.1, rfl⟩
  · rw [mem_powersetCard] at hK
    have hiK : i ∉ K := fun h => by simpa using hK.1 h
    rw [mem_filter, mem_powersetCard, card_insert_of_notMem hiK, hK.2]
    exact ⟨⟨subset_univ _, rfl⟩, mem_insert_self i K⟩
  · rw [mem_filter] at hJ
    exact insert_erase hJ.2
  · rw [mem_powersetCard] at hK
    have hiK : i ∉ K := fun h => by simpa using hK.1 h
    exact erase_insert hiK

-- A product over the `k`-subsets of products over their elements.
private lemma prod_powersetCard_prod {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (k : ℕ) : ∏ J ∈ powersetCard (k + 1) univ, ∏ i ∈ J, q i =
      ∏ i, q i ^ (Fintype.card ι - 1).choose k := by
  classical
  rw [prod_comm' (t' := univ) (s' := fun i => (powersetCard (k + 1) univ).filter (i ∈ ·))
    (fun J i => by simp only [mem_filter, mem_univ, and_true])]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const, card_filter_mem_powersetCard]

-- The inequality of the arithmetic and geometric means for a family indexed by a finset.
private lemma rpow_prod_le_mean {α : Type*} (P : Finset α) (z : α → ℝ) (hz : ∀ J ∈ P, 0 ≤ z J)
    (hP : P.Nonempty) : (∏ J ∈ P, z J) ^ ((P.card : ℝ)⁻¹) ≤ (∑ J ∈ P, z J) / P.card := by
  have hc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  rw [← Real.finsetProd_rpow P z hz, div_eq_inv_mul, mul_sum]
  exact Real.geom_mean_le_arith_mean_weighted P (fun _ => (P.card : ℝ)⁻¹) z
    (fun _ _ => (inv_pos.2 hc).le) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) hz

/-! ### Attempts over prompts -/

variable {M b : ℕ}

/-- **Probability of an outcome of attempts with several prompts.** Let $M, b \in \mathbb{N}$. An
outcome $\omega$ of $b$ attempts with each of $M$ prompts says, for every prompt $j \in \{1, \dots,
M\}$ and every $l < b$, whether the $l$-th attempt with the prompt $j$ is right. For real rates
$p_1, \dots, p_M$, the weight of $\omega$ is $$w(\omega) = \prod_{j = 1}^{M} \prod_{l < b} a_{j,
l}(\omega),$$ where $a_{j, l}(\omega) = p_j$ when the $l$-th attempt with the prompt $j$ is right
and $1 - p_j$ otherwise; an empty product is $1$. For rates in $[0, 1]$ it is the probability of
$\omega$ when all the attempts are independent.

Source: introduced here. -/
def attemptWeight (p : Fin M → ℝ) (ω : Fin M × Fin b → Bool) : ℝ :=
  ∏ i, if ω i then p i.1 else 1 - p i.1

/-- **Number of right attempts with one prompt.** Let $M, b \in \mathbb{N}$. An outcome $\omega$ of
$b$ attempts with each of $M$ prompts says, for every prompt $j \in \{1, \dots, M\}$ and every $l <
b$, whether the $l$-th attempt with the prompt $j$ is right. For a prompt $j$, $S_j(\omega)$ is the
number of $l < b$ such that the $l$-th attempt with the prompt $j$ is right.

Source: introduced here. -/
def rightCount (ω : Fin M × Fin b → Bool) (j : Fin M) : ℕ :=
  (univ.filter fun l => ω (j, l) = true).card

/-- **Stratified estimate of the success of several prompts.** Let $M, b \in \mathbb{N}$. An outcome
$\omega$ of $b$ attempts with each of $M$ prompts says, for every prompt $j \in \{1, \dots, M\}$ and
every $l < b$, whether the $l$-th attempt with the prompt $j$ is right. Let $S_j$ be the number of
right attempts with the prompt $j$, and $n \in \mathbb{N}$. The stratified estimate of the
probability that some of $n$ attempts with each prompt is right is $$1 - \prod_{j = 1}^{M}
\Bigl(\binom{b - S_j}{n} \Big/ \binom{b}{n}\Bigr),$$
with $\binom{m}{k} = 0$ for $k > m$ and a division by $0$ equal to $0$.

Source: [I. Labiad, M. Kowalski, M. Schoenauer, R. Munos and J. Kempe, *Beyond Repeated Sampling:
Learning Search Policies for LLM Reasoning*, arXiv:2609.26704v1, 2026 (read: Appendix
A)][labiad2026search]. -/
noncomputable def stratified (b n : ℕ) (ω : Fin M × Fin b → Bool) : ℝ :=
  1 - ∏ j, (1 - passAtKEstimator b n (rightCount ω j))

/-- **Pooled estimate of the success of several prompts.** Let $M, b \in \mathbb{N}$. An outcome
$\omega$ of $b$ attempts with each of $M$ prompts says, for every prompt $j \in \{1, \dots, M\}$ and
every $l < b$, whether the $l$-th attempt with the prompt $j$ is right. Let $S$ be the number of
right attempts among all $M b$ attempts, and $n \in \mathbb{N}$. The pooled estimate of the
probability that some of $n$ attempts with each prompt is right is the pass@$M n$ estimator from all
the attempts together, $$1 - \binom{M b - S}{M n} \Big/ \binom{M b}{M n},$$ with $\binom{m}{k} = 0$
for $k > m$ and a division by $0$ equal to $0$.

Source: [I. Labiad, M. Kowalski, M. Schoenauer, R. Munos and J. Kempe, *Beyond Repeated Sampling:
Learning Search Policies for LLM Reasoning*, arXiv:2609.26704v1, 2026 (read: Appendix
A)][labiad2026search]. -/
noncomputable def pooled (b n : ℕ) (ω : Fin M × Fin b → Bool) : ℝ :=
  passAtKEstimator (M * b) (M * n) (∑ j, rightCount ω j)

private lemma card_wrong_prompt (ω : Fin M × Fin b → Bool) (j : Fin M) :
    (univ.filter fun l => ω (j, l) = false).card = b - rightCount ω j := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
    (fun l => ω (j, l) = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
  rw [rightCount]
  omega

private lemma card_wrong (ω : Fin M × Fin b → Bool) :
    (univ.filter fun i => ω i = false).card = M * b - ∑ j, rightCount ω j := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin M × Fin b)))
    (fun i => ω i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_prod, Fintype.card_fin] at h
  have hs : (univ.filter fun i : Fin M × Fin b => ω i = true).card = ∑ j, rightCount ω j := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [rightCount, card_filter]
  omega

/-! ### The effective rate -/

/-- **Yield of a prompt.** For a rate $p \in \mathbb{R}$, the yield is $\lambda(p) = -\log(1 - p)$,
with $\log$ the natural logarithm, $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$. For $p \in [0,
1)$, $n$ independent attempts at the rate $p$ all fail with probability $e^{-n \lambda(p)}$.

Source: introduced here as notation. -/
noncomputable def yield (p : ℝ) : ℝ := -Real.log (1 - p)

/-- **Effective rate of several prompts.** For $M \in \mathbb{N}$ and real rates $p_1, \dots, p_M$,
the effective rate is $$p_{\mathrm{eff}} = 1 - \Bigl(\prod_{j = 1}^{M} (1 - p_j)\Bigr)^{1/M},$$
where $x^{1/M}$ is the real power: $0^{1/M} = 0$ for $M \ge 1$, $x^{1/M} = |x|^{1/M} \cos(\pi / M)$
for $x < 0$, and $1/0 = 0$, so that $p_{\mathrm{eff}} = 0$ for $M = 0$. For $M \ge 1$ and rates in
$[0, 1)$, $M n$ attempts at the rate $p_{\mathrm{eff}}$ all fail with the probability that $n$
attempts with each prompt all fail. All attempts are independent, including across prompts.

Source: [I. Labiad, M. Kowalski, M. Schoenauer, R. Munos and J. Kempe, *Beyond Repeated Sampling:
Learning Search Policies for LLM Reasoning*, arXiv:2609.26704v1, 2026 (read: Appendix
A)][labiad2026search]. -/
noncomputable def effectiveRate (p : Fin M → ℝ) : ℝ := 1 - (∏ j, (1 - p j)) ^ ((M : ℝ)⁻¹)

-- The logarithm of a product of powers of the probabilities of failure.
private lemma log_prod_pow {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ j, p j < 1) (n : ℕ) :
    Real.log (∏ j ∈ s, (1 - p j) ^ n) = n * ∑ j ∈ s, Real.log (1 - p j) := by
  rw [Real.log_prod (fun j _ => pow_ne_zero n (by linarith [hp j])), mul_sum]
  exact sum_congr rfl fun j _ => Real.log_pow (1 - p j) n

/-- **The effective rate of several prompts.** Let $M \ge 1$ prompts (for instance hints or
concepts) for one question give right answers with the probabilities $p_1, \dots, p_M \in [0, 1)$,
independently from attempt to attempt. Let
$\mathrm{pass@}k(p) = 1 - (1 - p)^k$, let $\lambda(p) = -\log(1 - p)$ be the yield of a prompt of
rate $p$, and let $p_{\mathrm{eff}} = 1 - \bigl(\prod_j (1 - p_j)\bigr)^{1/M}$ be the effective
rate. Then:

1. for every $n$, $1 - \prod_j \bigl(1 - \mathrm{pass@}n(p_j)\bigr) =
   \mathrm{pass@}(M n)(p_{\mathrm{eff}})$: $n$ attempts with each prompt succeed at least once with
   the probability of $M n$ attempts at the effective rate;
2. $\frac{1}{M} \sum_j p_j \le p_{\mathrm{eff}}$, and $p_{\mathrm{eff}} \le p_j$ for some $j$;
3. for every $n \ge 1$ and every $p_0 \in [0, 1)$,
   $\mathrm{pass@}(M n)(p_0) < 1 - \prod_j (1 - p_j)^n$ if and only if
   $\lambda(p_0) < \frac{1}{M} \sum_j \lambda(p_j)$: splitting $M n$ attempts over the $M$ prompts
   beats $M n$ attempts with one prompt of rate $p_0$ exactly when the mean yield is larger;
4. for $M + 1$ prompts with rates $p_1, \dots, p_{M+1} \in [0, 1)$ and $n, n' \ge 1$ with
   $M n = (M + 1) n'$, $1 - \prod_{j \le M} (1 - p_j)^n < 1 - \prod_{j \le M + 1} (1 - p_j)^{n'}$ if
   and only if $\frac{1}{M} \sum_{j \le M} \lambda(p_j) < \lambda(p_{M+1})$: spreading the same
   number of attempts over one more prompt helps exactly when the yield of the new prompt is
   larger than the mean yield of the others.

Source: [I. Labiad, M. Kowalski, M. Schoenauer, R. Munos and J. Kempe, *Beyond Repeated Sampling:
Learning Search Policies for LLM Reasoning*, arXiv:2609.26704v1, 2026 (read: Appendix
A)][labiad2026search], for every item; derived here: the conditions $M \ge 1$ and $n, n' \ge 1$. -/
theorem effective_rate (hM : 0 < M) (p : Fin M → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j < 1) :
    (∀ n, 1 - ∏ j, (1 - passAtK n (p j)) = passAtK (M * n) (effectiveRate p)) ∧
    ((∑ j, p j) / M ≤ effectiveRate p ∧ ∃ j, effectiveRate p ≤ p j) ∧
    (∀ n, 0 < n → ∀ p₀, 0 ≤ p₀ → p₀ < 1 →
      (passAtK (M * n) p₀ < 1 - ∏ j, (1 - passAtK n (p j)) ↔
        yield p₀ < (∑ j, yield (p j)) / M)) ∧
    ∀ p' : Fin (M + 1) → ℝ, (∀ j, 0 ≤ p' j ∧ p' j < 1) → ∀ n n', 0 < n' →
      M * n = (M + 1) * n' →
      (1 - ∏ j : Fin M, (1 - p' (Fin.castSucc j)) ^ n < 1 - ∏ j, (1 - p' j) ^ n' ↔
        (∑ j : Fin M, yield (p' (Fin.castSucc j))) / M < yield (p' (Fin.last M))) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : ∀ j, 0 < 1 - p j := fun j => by linarith [(hp j).2]
  set G := ∏ j, (1 - p j) with hG
  have hG0 : 0 < G := prod_pos fun j _ => hq j
  have hpass : ∀ n j, 1 - passAtK n (p j) = (1 - p j) ^ n := fun n j => by
    rw [passAtK]
    ring
  have heff : 1 - effectiveRate p = G ^ ((M : ℝ)⁻¹) := by
    rw [effectiveRate]
    ring
  refine ⟨fun n => ?_, ⟨?_, ?_⟩, fun n hn p₀ hp₀0 hp₀1 => ?_, fun p' hp' n n' hn' hnn' => ?_⟩
  · -- the product is a power of the effective rate
    simp only [hpass]
    rw [passAtK, heff, pow_mul, Real.rpow_inv_natCast_pow hG0.le hM.ne', prod_pow]
  · -- the mean rate is at most the effective rate
    have hamgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin M => (M : ℝ)⁻¹)
      (fun j => 1 - p j) (fun _ _ => (inv_pos.2 hMr).le)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hMr.ne'])
      (fun j _ => (hq j).le)
    rw [Real.finsetProd_rpow univ _ (fun j _ => (hq j).le), ← hG, ← mul_sum, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hamgm
    have h2 : (∑ j, p j) / M = 1 - (M : ℝ)⁻¹ * (M - ∑ j, p j) := by
      field_simp
      ring
    rw [h2, effectiveRate, ← hG]
    linarith
  · -- the effective rate is at most the largest rate
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max p
    refine ⟨j, ?_⟩
    have hle : (1 - p j) ^ M ≤ G := by
      have h := prod_le_prod₀ (s := (univ : Finset (Fin M))) (f := fun _ => 1 - p j)
        (g := fun i => 1 - p i) (fun _ _ => (hq j).le) fun i _ => by linarith [hj i]
      rwa [prod_const, card_univ, Fintype.card_fin] at h
    have h3 := Real.rpow_le_rpow (pow_nonneg (hq j).le M) hle (inv_pos.2 hMr).le
    rw [Real.pow_rpow_inv_natCast (hq j).le hM.ne'] at h3
    rw [effectiveRate, ← hG]
    linarith
  · -- splitting over the prompts beats one prompt exactly when the mean yield is larger
    have hq₀ : 0 < 1 - p₀ := by linarith
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hpass]
    rw [passAtK, sub_lt_sub_iff_left, ← Real.log_lt_log_iff (prod_pos fun j _ => pow_pos (hq j) n)
      (pow_pos hq₀ _), log_prod_pow univ p (fun j => (hp j).2), Real.log_pow, yield]
    simp only [yield, sum_neg_distrib, neg_div, neg_lt_neg_iff]
    rw [div_lt_iff₀ hMr]
    push_cast
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · -- one more prompt helps exactly when its yield is larger than the mean yield of the others
    have hq' : ∀ j, 0 < 1 - p' j := fun j => by linarith [(hp' j).2]
    have hn'r : (0 : ℝ) < n' := by exact_mod_cast hn'
    have hnn'r : (M : ℝ) * n = (M + 1) * n' := by exact_mod_cast hnn'
    rw [sub_lt_sub_iff_left, ← Real.log_lt_log_iff (prod_pos fun j _ => pow_pos (hq' j) n')
      (prod_pos fun j _ => pow_pos (hq' _) n),
      log_prod_pow univ p' (fun j => (hp' j).2), log_prod_pow univ (fun j => p' (Fin.castSucc j))
        (fun j => (hp' _).2), Fin.sum_univ_castSucc]
    simp only [yield, sum_neg_distrib, neg_div, neg_lt_neg_iff]
    set L := ∑ j : Fin M, Real.log (1 - p' (Fin.castSucc j))
    set l := Real.log (1 - p' (Fin.last M))
    rw [lt_div_iff₀ hMr]
    have key : (M : ℝ) * (n' * (L + l)) - M * (n * L) = n' * (M * l - L) := by
      have : (M : ℝ) * (n * L) = (M + 1) * n' * L := by rw [← hnn'r]; ring
      rw [this]
      ring
    constructor
    · intro h
      have h1 : (M : ℝ) * (n' * (L + l)) < M * (n * L) := mul_lt_mul_of_pos_left h hMr
      have h2 : n' * (M * l - L) < 0 := by linarith
      have h3 : M * l - L < 0 := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith
    · intro h
      have h2 : n' * (M * l - L) < 0 := mul_neg_of_pos_of_neg hn'r (by linarith)
      have h1 : (M : ℝ) * (n' * (L + l)) < M * (n * L) := by linarith
      exact lt_of_mul_lt_mul_left h1 hMr.le

/-! ### Estimating the success from more attempts -/

-- The mean of the product over the prompts of the numbers of `n`-subsets of wrong attempts.
private lemma mean_prod_choose (p : Fin M → ℝ) (n : ℕ) :
    expectation (attemptWeight (b := b) p) (fun ω =>
      ∏ j, ((((univ.filter fun l => ω (j, l) = false).card.choose n : ℕ) : ℝ))) =
        (b.choose n : ℝ) ^ M * ∏ j, (1 - p j) ^ n := by
  unfold expectation attemptWeight
  -- expand the product of sums over the subsets of each prompt
  have hexp : ∀ ω : Fin M × Fin b → Bool,
      ∏ j, ((((univ.filter fun l => ω (j, l) = false).card.choose n : ℕ) : ℝ)) =
        ∑ Js ∈ Fintype.piFinset (fun _ : Fin M => powersetCard n (univ : Finset (Fin b))),
          ∏ i : Fin M × Fin b, (if i.2 ∈ Js i.1 then (if ω i = false then 1 else 0) else 1) :=
    fun ω => by
      simp_rw [choose_card_wrong (fun l => ω (_, l)) n]
      rw [prod_univ_sum]
      refine sum_congr rfl fun Js _ => ?_
      rw [Fintype.prod_prod_type]
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  have hJ : ∀ Js ∈ Fintype.piFinset (fun _ : Fin M => powersetCard n (univ : Finset (Fin b))),
      ∑ ω : Fin M × Fin b → Bool, (∏ i, if ω i then p i.1 else 1 - p i.1) *
        ∏ i : Fin M × Fin b, (if i.2 ∈ Js i.1 then (if ω i = false then 1 else 0) else 1) =
          ∏ j, (1 - p j) ^ n := fun Js hJs => by
    rw [sum_weight_prod (fun i : Fin M × Fin b => p i.1) (fun i => i.2 ∈ Js i.1),
      Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    dsimp only
    rw [Fintype.prod_ite_mem, prod_const]
    rw [Fintype.mem_piFinset] at hJs
    rw [(mem_powersetCard.1 (hJs j)).2]
  rw [sum_congr rfl hJ, sum_const, Fintype.card_piFinset, prod_const, card_powersetCard,
    card_univ, Fintype.card_fin, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

-- The mean number of `k`-subsets of all the wrong attempts.
private lemma mean_choose (p : Fin M → ℝ) (k : ℕ) :
    expectation (attemptWeight (b := b) p)
        (fun ω => (((univ.filter fun i => ω i = false).card.choose k : ℕ) : ℝ)) =
      ∑ J ∈ powersetCard k (univ : Finset (Fin M × Fin b)), ∏ i ∈ J, (1 - p i.1) :=
  sum_weight_choose (fun i : Fin M × Fin b => p i.1) k


/-- **Estimating the success of several prompts.** Let $M$ prompts (for instance hints or
concepts) for one question give right answers with the probabilities $p_1, \dots, p_M \in [0, 1]$,
and make $b$ attempts with each prompt, all independent. Let $S_j$ be the number of right attempts
with the prompt $j$ and $S = \sum_j S_j$. For $n \ge 0$, the stratified estimate is
$1 - \prod_j \bigl(\binom{b - S_j}{n} \big/ \binom{b}{n}\bigr)$ and the pooled estimate is
$1 - \binom{M b - S}{M n} \big/ \binom{M b}{M n}$, with $\binom{m}{k} = 0$ for $k > m$ and a
division by $0$ equal to $0$. Then:

1. the outcomes of the attempts have nonnegative probabilities that sum to $1$, and some attempt
   is right with probability $1 - \prod_j (1 - p_j)^b$;
2. if $n \le b$, the mean of the stratified estimate is $1 - \prod_j (1 - p_j)^n$, the probability
   that some of $n$ attempts with each prompt is right;
3. the mean of the pooled estimate is
   $1 - \binom{M b}{M n}^{-1} \sum_J \prod_{(j, l) \in J} (1 - p_j)$, where $J$ runs over the sets
   of $M n$ of the $M b$ attempts, $(j, l)$ being the $l$-th attempt with the prompt $j$;
4. if $n \le b$, the mean of the pooled estimate is at most $1 - \prod_j (1 - p_j)^n$: the pooled
   estimate is too small on average, or exact;
5. if $n \le b$ and all the rates $p_j$ are equal, the mean of the pooled estimate is
   $1 - \prod_j (1 - p_j)^n$.

Source: [I. Labiad, M. Kowalski, M. Schoenauer, R. Munos and J. Kempe, *Beyond Repeated Sampling:
Learning Search Policies for LLM Reasoning*, arXiv:2609.26704v1, 2026 (read: Appendix
A)][labiad2026search], for the stratified estimate and its mean, and for the inequality and the
equality of items 4 and 5; derived here: the exact mean of item 3, rates equal to $1$, and the
condition $n \le b$. -/
theorem attempts_over_prompts (p : Fin M → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (b n : ℕ) :
    ((∀ ω : Fin M × Fin b → Bool, 0 ≤ attemptWeight p ω) ∧
      ∑ ω : Fin M × Fin b → Bool, attemptWeight p ω = 1) ∧
    expectation (attemptWeight (b := b) p) (fun ω => if ∀ i, ω i = false then 0 else 1) =
      1 - ∏ j, (1 - p j) ^ b ∧
    (n ≤ b → expectation (attemptWeight p) (stratified b n) = 1 - ∏ j, (1 - p j) ^ n) ∧
    expectation (attemptWeight p) (pooled b n) = 1 -
      (∑ J ∈ powersetCard (M * n) (univ : Finset (Fin M × Fin b)), ∏ i ∈ J, (1 - p i.1)) /
        ((M * b).choose (M * n) : ℕ) ∧
    (n ≤ b → expectation (attemptWeight p) (pooled b n) ≤ 1 - ∏ j, (1 - p j) ^ n) ∧
    (n ≤ b → ∀ p₀, (∀ j, p j = p₀) →
      expectation (attemptWeight p) (pooled b n) = 1 - ∏ j, (1 - p j) ^ n) := by
  have hq : ∀ j, 0 ≤ 1 - p j := fun j => by linarith [(hp j).2]
  have hmass : ∑ ω : Fin M × Fin b → Bool, attemptWeight p ω = 1 :=
    sum_weight (fun i : Fin M × Fin b => p i.1)
  -- the mean of `1 - f` is `1 -` the mean of `f`
  have hmean_sub : ∀ f : (Fin M × Fin b → Bool) → ℝ,
      expectation (attemptWeight p) (fun ω => 1 - f ω) = 1 - expectation (attemptWeight p) f :=
    fun f => (expectation_sub _ (fun _ => 1) f).trans (by rw [expectation_const hmass])
  -- the pooled estimate through the wrong attempts
  have hpooled : ∀ ω : Fin M × Fin b → Bool, pooled b n ω = 1 -
      (((univ.filter fun i => ω i = false).card.choose (M * n) : ℕ) : ℝ) /
        ((M * b).choose (M * n) : ℕ) := fun ω => by
    rw [pooled, passAtKEstimator, card_wrong]
  have hpooled_mean : expectation (attemptWeight p) (pooled b n) = 1 -
      (∑ J ∈ powersetCard (M * n) (univ : Finset (Fin M × Fin b)), ∏ i ∈ J, (1 - p i.1)) /
        ((M * b).choose (M * n) : ℕ) := by
    have h := hmean_sub (fun ω : Fin M × Fin b → Bool =>
      (((univ.filter fun i => ω i = false).card.choose (M * n) : ℕ) : ℝ) /
        ((M * b).choose (M * n) : ℕ))
    have e : expectation (attemptWeight p) (fun ω : Fin M × Fin b → Bool =>
        (((univ.filter fun i => ω i = false).card.choose (M * n) : ℕ) : ℝ) /
          ((M * b).choose (M * n) : ℕ)) =
        (∑ J ∈ powersetCard (M * n) (univ : Finset (Fin M × Fin b)), ∏ i ∈ J, (1 - p i.1)) /
          ((M * b).choose (M * n) : ℕ) := by
      rw [← mean_choose p (M * n), expectation, expectation, sum_div]
      exact sum_congr rfl fun ω _ => by ring
    rw [← e, ← h]
    exact congrArg (expectation (attemptWeight p)) (funext hpooled)
  refine ⟨⟨fun ω => prod_nonneg fun i _ => ?_, hmass⟩, ?_, fun hnb => ?_, hpooled_mean,
    fun hnb => ?_, fun hnb p₀ hp₀ => ?_⟩
  · split_ifs
    · exact (hp i.1).1
    · exact hq i.1
  · -- some attempt is right
    have h := sum_weight_prod (fun i : Fin M × Fin b => p i.1) (fun _ => True)
    simp only [ite_true, Fintype.prod_boole] at h
    have e : expectation (attemptWeight (b := b) p) (fun ω => if ∀ i, ω i = false then 0 else 1) =
        1 - expectation (attemptWeight (b := b) p)
          (fun ω => if ∀ i, ω i = false then 1 else 0) := by
      rw [← hmean_sub]
      exact congrArg (expectation (attemptWeight p)) (funext fun ω => by split_ifs <;> ring)
    rw [e, expectation]
    simp only [attemptWeight]
    rw [h, Fintype.prod_prod_type]
    simp only [prod_const, card_univ, Fintype.card_fin]
  · -- the stratified estimate is unbiased
    have hC : (b.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnb).ne'
    have hs : stratified b n = fun ω => 1 - ((b.choose n : ℝ) ^ M)⁻¹ *
        ∏ j, ((((univ.filter fun l => ω (j, l) = false).card.choose n : ℕ) : ℝ)) :=
      funext fun ω => by
        have h1 : ∀ j, 1 - passAtKEstimator b n (rightCount ω j) =
            ((((univ.filter fun l => ω (j, l) = false).card.choose n : ℕ) : ℝ)) / b.choose n :=
          fun j => by
            rw [passAtKEstimator, card_wrong_prompt]
            ring
        rw [stratified, prod_congr rfl fun j _ => h1 j, prod_div_distrib, prod_const, card_univ,
          Fintype.card_fin, div_eq_inv_mul]
    rw [hs, hmean_sub]
    have h := mean_prod_choose (b := b) p n
    unfold expectation at h ⊢
    simp_rw [mul_left_comm _ ((b.choose n : ℝ) ^ M)⁻¹, ← mul_sum, h]
    field_simp
  · -- the pooled estimate is too small on average
    rw [hpooled_mean, sub_le_sub_iff_left]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    set C := (M * b).choose (M * n) with hCdef
    have hk : M * n ≤ M * b := Nat.mul_le_mul_left M hnb
    have hC : 0 < C := Nat.choose_pos hk
    obtain ⟨k', hk'⟩ : ∃ k', M * n = k' + 1 := ⟨M * n - 1, by
      have := Nat.mul_pos hM hn
      omega⟩
    set P := powersetCard (M * n) (univ : Finset (Fin M × Fin b)) with hP
    have hPcard : P.card = C := by
      rw [hP, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hPne : P.Nonempty := by
      rw [hP, powersetCard_nonempty, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      exact hk
    have hamgm := rpow_prod_le_mean P (fun J => ∏ i ∈ J, (1 - p i.1))
      (fun J _ => prod_nonneg fun i _ => hq i.1) hPne
    rw [hPcard] at hamgm
    -- the product over the subsets
    have hcb : ((M * b - 1).choose k') * b = n * C := by
      have h := Nat.add_one_mul_choose_eq (M * b - 1) k'
      have hMb : M * b - 1 + 1 = M * b := by
        have := Nat.mul_pos hM (lt_of_lt_of_le hn hnb)
        omega
      rw [hMb, ← hk'] at h
      apply Nat.eq_of_mul_eq_mul_left hM
      calc M * ((M * b - 1).choose k' * b) = M * b * (M * b - 1).choose k' := by ring
        _ = (M * b).choose (M * n) * (M * n) := h
        _ = M * (n * C) := by rw [hCdef]; ring
    have hprod : ∏ J ∈ P, ∏ i ∈ J, (1 - p i.1) = (∏ j, (1 - p j) ^ n) ^ C := by
      rw [hP, hk', prod_powersetCard_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.prod_prod_type]
      simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← prod_pow]
      refine prod_congr rfl fun j _ => ?_
      rw [hcb]
    rw [hprod, Real.pow_rpow_inv_natCast (prod_nonneg fun j _ => pow_nonneg (hq j) n)
      hC.ne'] at hamgm
    exact hamgm
  · -- equal rates: the pooled estimate is unbiased
    rw [hpooled_mean]
    have hk : M * n ≤ M * b := Nat.mul_le_mul_left M hnb
    have hC : ((M * b).choose (M * n) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hsum : ∑ J ∈ powersetCard (M * n) (univ : Finset (Fin M × Fin b)),
        ∏ i ∈ J, (1 - p i.1) = (M * b).choose (M * n) * (1 - p₀) ^ (M * n) := by
      rw [sum_congr rfl fun J hJ => by
        rw [prod_congr rfl fun i _ => by rw [hp₀ i.1], prod_const, (mem_powersetCard.1 hJ).2],
        sum_const, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ hC]
    simp only [hp₀, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm n M]

end Cslib.MachineLearning.VerifiableRewards.AttemptsOverPrompts
