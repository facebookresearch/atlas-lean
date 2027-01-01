/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL
public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import CSLibExt.MachineLearning.KLRegularizedRewardError
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability

/-!
# Soft values written with the log-ratios of a policy

For an autoregressive policy `π` and a reference policy `π_ref` over a finite vocabulary, a
coefficient `β` and a number `v`, let
`Q_t(h) = v + β ∑_{i<t} log (π(h_i | h_{<i}) / π_ref(h_i | h_{<i}))` be the sum of `v` and `β`
times the log-ratios of the first `t` tokens of a prefix `h`.

* `logRatioValue`: these values.
* `logRatioValue_spec`: if both the policy and the reference have positive next-token probabilities
  and `β ≠ 0`, they satisfy the soft Bellman equations between consecutive tokens, and the terminal
  error `r − Q_T` equals `β log (π*/π) + V* − v`, where `π*` is the reference law tilted by the
  reward, for `β > 0` the optimal law of KL-regularized reward maximization over whole sequences,
  and `V* = β log Z`; and the law of `π` is the reference law tilted by `Q_T`.
* `logRatioValue_terminal_error_spec`: for such policies and `β > 0`, bounds on the terminal error
  control `V* − v`, the two divergences between `π*` and the law of `π`, and the objective of `π`;
  the error vanishes exactly at the optimum; and its mean square under any law splits into a
  variance and a squared bias.

## References

* [T. Cohen, D. W. Zhang, K. Zheng, Y. Tang, R. Munos and G. Synnaeve, *Soft Policy Optimization:
  Online Off-Policy RL for Sequence Models*, arXiv:2503.05453, 2025][cohen2025soft], Section 2.4
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.TokenLevelKL

open MeasureTheory InformationTheory Finset KLRegularizedReward
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {V : Type*}

/-- **Soft values written with the log-ratios of a policy.** Let $V$ be a finite vocabulary, and let
$\pi$ and $\pi_{\mathrm{ref}}$ be autoregressive policies, giving for every prefix $h \in V^t$
probability mass functions $\pi(\cdot \mid h)$ and $\pi_{\mathrm{ref}}(\cdot \mid h)$ on $V$. For
real numbers $\beta$ and $v$, the value of a prefix $h = (h_0, \dots, h_{t-1})$ is

$$Q_t(h) = v + \beta \sum_{i=0}^{t-1} \log
\frac{\pi(h_i \mid h_0, \dots, h_{i-1})}{\pi_{\mathrm{ref}}(h_i \mid h_0, \dots, h_{i-1})},$$

with the conventions $\log 0 = 0$ and $x / 0 = 0$.

Source: the cumulative Q-parameterization of [T. Cohen, D. W. Zhang, K. Zheng, Y. Tang, R. Munos and
G. Synnaeve, *Soft Policy Optimization: Online Off-Policy RL for Sequence Models*, arXiv:2503.05453,
2025, Section 2.4][cohen2025soft] (not read; unverified), with $v$ in the place of its initial value
$\hat Q_0$; here for every real $\beta$, with the conventions $\log 0 = 0$ and $x / 0 = 0$. -/
noncomputable def logRatioValue (π πref : (t : ℕ) → (Fin t → V) → PMF V) (β v : ℝ) (t : ℕ)
    (h : Fin t → V) : ℝ :=
  v + β * ∑ i, tokenLogRatio π πref h i

variable [Fintype V]

/-- **Reference law of sequences tilted by a reward.** Let $V$ be a finite set of tokens,
$\pi_{\mathrm{ref}}$ an autoregressive policy, giving for every prefix $h \in V^t$ a probability
mass function $\pi_{\mathrm{ref}}(\cdot \mid h)$, and $\pi_{\mathrm{ref}, T}(a) = \prod_{i < T}
\pi_{\mathrm{ref}}(a_i \mid a_0, \dots, a_{i-1})$ the law of the sequences $a \in V^T$; let $\beta$
be a real number and $r$ a real function on $V^T$, and let $Z = \sum_{a \in V^T} \pi_{\mathrm{ref},
T}(a)\, e^{r(a)/\beta}$, where $r/\beta$ is read as $0$ when $\beta = 0$. The tilted law is
$\pi^*(a) = \pi_{\mathrm{ref}, T}(a)\, e^{r(a)/\beta} / Z$. For $\beta > 0$ it is the law of
sequences that maximizes the expected reward minus $\beta$ times the relative entropy from
$\pi_{\mathrm{ref}, T}$.

Source: introduced here as notation. -/
noncomputable def optimalSeqLaw (πref : (t : ℕ) → (Fin t → V) → PMF V) (β : ℝ) (T : ℕ)
    (r : (Fin T → V) → ℝ) : PMF (Fin T → V) :=
  optimalPolicy (fun q : Unit × (Fin T → V) => r q.2) (fun _ => seqLaw πref T) β ()

/-- **Optimal value of KL-regularized reward maximization over sequences.** Let $V$ be a finite set
of tokens, $\pi_{\mathrm{ref}}$ an autoregressive policy, giving for every prefix $h \in V^t$ a
probability mass function $\pi_{\mathrm{ref}}(\cdot \mid h)$, and $\pi_{\mathrm{ref}, T}(a) =
\prod_{i < T} \pi_{\mathrm{ref}}(a_i \mid a_0, \dots, a_{i-1})$ the law of the sequences $a \in
V^T$; let $\beta$ be a real number and $r$ a real function on $V^T$, and let $Z = \sum_{a \in V^T}
\pi_{\mathrm{ref}, T}(a)\, e^{r(a)/\beta}$, where $r/\beta$ is read as $0$ when $\beta = 0$. The
number is $V^* = \beta \log Z$, which is $0$ for $\beta = 0$. For $\beta > 0$ it is the largest
value of the expected reward minus $\beta$ times the relative entropy from $\pi_{\mathrm{ref}, T}$
over the laws of sequences.

Source: introduced here as notation. -/
noncomputable def optimalSeqValue (πref : (t : ℕ) → (Fin t → V) → PMF V) (β : ℝ) (T : ℕ)
    (r : (Fin T → V) → ℝ) : ℝ :=
  β * Real.log (partitionFunction (fun q : Unit × (Fin T → V) => r q.2) (fun _ => seqLaw πref T)
    β ())

omit [Fintype V] in
-- A positive autoregressive policy gives every sequence a positive probability.
private lemma seqLaw_toReal_pos {π : (t : ℕ) → (Fin t → V) → PMF V}
    (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0) (T : ℕ) (o : Fin T → V) :
    0 < (seqLaw π T o).toReal := by
  rw [seqLaw_apply, ENNReal.toReal_prod]
  exact Finset.prod_pos fun t _ => ENNReal.toReal_pos (hπ _ _ _) (PMF.apply_ne_top _ _)

omit [Fintype V] in
-- The sum of the log-ratios of a sequence is the log-ratio of its probabilities.
private lemma sum_tokenLogRatio_eq {π πref : (t : ℕ) → (Fin t → V) → PMF V}
    (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0) (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0)
    (T : ℕ) (o : Fin T → V) :
    ∑ i, tokenLogRatio π πref o i =
      Real.log ((seqLaw π T o).toReal / (seqLaw πref T o).toReal) := by
  have hp : ∀ i : Fin T, 0 < (π i (Fin.take i i.isLt.le o) (o i)).toReal := fun i =>
    ENNReal.toReal_pos (hπ _ _ _) (PMF.apply_ne_top _ _)
  have hq : ∀ i : Fin T, 0 < (πref i (Fin.take i i.isLt.le o) (o i)).toReal := fun i =>
    ENNReal.toReal_pos (hπref _ _ _) (PMF.apply_ne_top _ _)
  rw [Real.log_div (seqLaw_toReal_pos hπ T o).ne' (seqLaw_toReal_pos hπref T o).ne',
    seqLaw_apply π, seqLaw_apply πref, ENNReal.toReal_prod, ENNReal.toReal_prod,
    Real.log_prod fun i _ => (hp i).ne', Real.log_prod fun i _ => (hq i).ne',
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tokenLogRatio, Real.log_div (hp i).ne' (hq i).ne']

omit [Fintype V] in
-- The value after one more token: the value of the prefix plus `β` times the new log-ratio.
private lemma logRatioValue_snoc {π πref : (t : ℕ) → (Fin t → V) → PMF V}
    (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0) (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0)
    (β v : ℝ) (t : ℕ) (h : Fin t → V) (a : V) :
    logRatioValue π πref β v (t + 1) (Fin.snoc (α := fun _ => V) h a) =
      logRatioValue π πref β v t h + β * Real.log ((π t h a).toReal / (πref t h a).toReal) := by
  have hp := ENNReal.toReal_pos (hπ t h a) (PMF.apply_ne_top _ _)
  have hq := ENNReal.toReal_pos (hπref t h a) (PMF.apply_ne_top _ _)
  rw [logRatioValue, logRatioValue, sum_tokenLogRatio_eq hπ hπref, sum_tokenLogRatio_eq hπ hπref,
    seqLaw_succ_snoc, seqLaw_succ_snoc, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_comm,
    Real.log_mul (div_pos (seqLaw_toReal_pos hπ t h) (seqLaw_toReal_pos hπref t h)).ne'
      (div_pos hp hq).ne']
  ring

omit [Fintype V] in
-- Averages under a probability mass function lie between the bounds of the averaged function.
private lemma le_sum_mul {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ} {m : ℝ}
    (h : ∀ a, m ≤ f a) : m ≤ ∑ a, (μ a).toReal * f a := by
  calc m = ∑ a, (μ a).toReal * m := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

omit [Fintype V] in
private lemma sum_mul_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ} {M : ℝ}
    (h : ∀ a, f a ≤ M) : ∑ a, (μ a).toReal * f a ≤ M := by
  calc ∑ a, (μ a).toReal * f a ≤ ∑ a, (μ a).toReal * M :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]

omit [Fintype V] in
-- The mean square of `β L + c` under a probability mass function: a variance and a squared mean.
private lemma sum_mul_sq_eq {α : Type*} [Fintype α] (ν : PMF α) (L : α → ℝ) (β c : ℝ) :
    ∑ a, (ν a).toReal * (β * L a + c) ^ 2 =
      β ^ 2 * ∑ a, (ν a).toReal * (L a - ∑ a', (ν a').toReal * L a') ^ 2 +
        (c + β * ∑ a, (ν a).toReal * L a) ^ 2 := by
  have hs1 := sum_toReal_eq_one ν
  have expand : ∀ (x y z : ℝ), ∑ a, (ν a).toReal * (x * L a ^ 2 + y * L a + z) =
      x * ∑ a, (ν a).toReal * L a ^ 2 + y * ∑ a, (ν a).toReal * L a + z := by
    intro x y z
    have e : ∀ a, (ν a).toReal * (x * L a ^ 2 + y * L a + z) =
        x * ((ν a).toReal * L a ^ 2) + y * ((ν a).toReal * L a) + z * (ν a).toReal :=
      fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs1, mul_one]
  have e1 : ∀ a, (β * L a + c) ^ 2 = β ^ 2 * L a ^ 2 + 2 * β * c * L a + c ^ 2 :=
    fun a => by ring
  have e2 : ∀ a, (L a - ∑ a', (ν a').toReal * L a') ^ 2 = 1 * L a ^ 2 +
      (-2 * ∑ a', (ν a').toReal * L a') * L a + (∑ a', (ν a').toReal * L a') ^ 2 :=
    fun a => by ring
  simp only [e1, e2]
  rw [expand, expand]
  ring

-- The terminal error of the values.
private lemma terminal_error_eq {π πref : (t : ℕ) → (Fin t → V) → PMF V}
    (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0) (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0)
    {β : ℝ} (hβ : β ≠ 0) (v : ℝ) (T : ℕ) (r : (Fin T → V) → ℝ) (a : Fin T → V) :
    r a - logRatioValue π πref β v T a =
      β * Real.log ((optimalSeqLaw πref β T r a).toReal / (seqLaw π T a).toReal) +
        optimalSeqValue πref β T r - v := by
  have hZ := partitionFunction_pos (fun q : Unit × (Fin T → V) => r q.2)
    (fun _ => seqLaw πref T) β ()
  have hp := seqLaw_toReal_pos hπ T a
  have hq := seqLaw_toReal_pos hπref T a
  have hs : (optimalSeqLaw πref β T r a).toReal = (seqLaw πref T a).toReal *
      Real.exp (r a / β) / partitionFunction (fun q : Unit × (Fin T → V) => r q.2)
        (fun _ => seqLaw πref T) β () :=
    optimalPolicy_toReal _ _ β () a
  have hr : β * (r a / β) = r a := by field_simp
  rw [logRatioValue, sum_tokenLogRatio_eq hπ hπref, hs, optimalSeqValue,
    Real.log_div (div_pos (mul_pos hq (Real.exp_pos _)) hZ).ne' hp.ne',
    Real.log_div (mul_pos hq (Real.exp_pos _)).ne' hZ.ne',
    Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hp.ne' hq.ne']
  linear_combination (-1 : ℝ) * hr

-- The law of the sequences is the reference law tilted by the terminal values, with value `v`.
private lemma tilted_terminal {π πref : (t : ℕ) → (Fin t → V) → PMF V}
    (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0) (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0)
    {β : ℝ} (hβ : β ≠ 0) (v : ℝ) (T : ℕ) :
    partitionFunction (fun q : Unit × (Fin T → V) => logRatioValue π πref β v T q.2)
        (fun _ => seqLaw πref T) β () = Real.exp (v / β) ∧
      seqLaw π T = optimalSeqLaw πref β T (logRatioValue π πref β v T) := by
  have hterm : ∀ a, (seqLaw πref T a).toReal * Real.exp (logRatioValue π πref β v T a / β) =
      Real.exp (v / β) * (seqLaw π T a).toReal := by
    intro a
    have hp := seqLaw_toReal_pos hπ T a
    have hq := seqLaw_toReal_pos hπref T a
    rw [logRatioValue, sum_tokenLogRatio_eq hπ hπref, add_div, mul_div_cancel_left₀ _ hβ,
      Real.exp_add, Real.exp_log (div_pos hp hq)]
    field_simp
  have hZ : partitionFunction (fun q : Unit × (Fin T → V) => logRatioValue π πref β v T q.2)
      (fun _ => seqLaw πref T) β () = Real.exp (v / β) := by
    change ∑ a, (seqLaw πref T a).toReal * Real.exp (logRatioValue π πref β v T a / β) = _
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, sum_toReal_eq_one, mul_one]
  refine ⟨hZ, PMF.ext fun a => ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have h : (optimalSeqLaw πref β T (logRatioValue π πref β v T) a).toReal =
      (seqLaw πref T a).toReal * Real.exp (logRatioValue π πref β v T a / β) /
        partitionFunction (fun q : Unit × (Fin T → V) => logRatioValue π πref β v T q.2)
          (fun _ => seqLaw πref T) β () :=
    optimalPolicy_toReal _ _ β () a
  rw [h, hZ, hterm a]
  field_simp

/-- **For a policy with positive next-token probabilities and $\beta \ne 0$, the log-ratio values
satisfy the soft Bellman equations, and their terminal error is the log-ratio to the tilted law plus
$V^* - v$.** Let $V$ be a finite vocabulary, and let $\pi$ and $\pi_{\mathrm{ref}}$ be
autoregressive policies with positive next-token probabilities $\pi(a \mid h)$ and
$\pi_{\mathrm{ref}}(a \mid h)$ for every prefix $h \in V^t$ and token $a$; let $\pi_t$ and
$\pi_{\mathrm{ref}, t}$ be the laws of the first $t$ tokens, so that $\pi_t(h) = \prod_{i<t} \pi(h_i
\mid h_0, \dots, h_{i-1})$. For real numbers $\beta \ne 0$ and $v$ let $Q_t(h) = v + \beta
\sum_{i<t} \log(\pi(h_i \mid h_{<i}) / \pi_{\mathrm{ref}}(h_i \mid h_{<i}))$. For an integer $T \ge
0$ and a reward $r : V^T \to \mathbb{R}$, let $Z = \sum_{a \in V^T} \pi_{\mathrm{ref}, T}(a)\,
e^{r(a)/\beta}$, let $\pi^*(a) = \pi_{\mathrm{ref}, T}(a)\, e^{r(a)/\beta} / Z$ be the reference law
tilted by the reward, which for $\beta > 0$ is the optimal law of KL-regularized reward maximization
over the sequences of $T$ tokens, and let $V^* = \beta \log Z$. Then:

1. $Q_t(h) = v + \beta \log(\pi_t(h) / \pi_{\mathrm{ref}, t}(h))$ for every prefix $h \in V^t$;
2. $\beta \log \sum_{a \in V} \pi_{\mathrm{ref}}(a \mid h)\, e^{Q_{t+1}(h a)/\beta} = Q_t(h)$ for
   every prefix $h \in V^t$, where $h a$ is $h$ followed by $a$;
3. $r(a) - Q_T(a) = \beta \log(\pi^*(a) / \pi_T(a)) + V^* - v$ for every sequence $a \in V^T$;
4. $\pi_T$ is the reference law tilted by $Q_T$:
   $\pi_T(a) = \pi_{\mathrm{ref}, T}(a)\, e^{Q_T(a)/\beta} / Z_Q$ for every sequence $a \in V^T$,
   where $Z_Q = \sum_{a' \in V^T} \pi_{\mathrm{ref}, T}(a')\, e^{Q_T(a')/\beta}$, and
   $\beta \log Z_Q = v$.

Source: item 2, the soft Bellman equations for these values, is in [T. Cohen, D. W. Zhang, K. Zheng,
Y. Tang, R. Munos and G. Synnaeve, *Soft Policy Optimization: Online Off-Policy RL for Sequence
Models*, arXiv:2503.05453, 2025, Section 2.4][cohen2025soft] (not read; unverified). Derived here:
items 1, 3 and 4, with their proofs. -/
theorem logRatioValue_spec {π πref : (t : ℕ) → (Fin t → V) → PMF V}
    (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0) (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0)
    {β : ℝ} (hβ : β ≠ 0) (v : ℝ) :
    (∀ t (h : Fin t → V), logRatioValue π πref β v t h =
      v + β * Real.log ((seqLaw π t h).toReal / (seqLaw πref t h).toReal)) ∧
    (∀ t (h : Fin t → V), β * Real.log (∑ a, (πref t h a).toReal *
      Real.exp (logRatioValue π πref β v (t + 1) (Fin.snoc (α := fun _ => V) h a) / β)) =
        logRatioValue π πref β v t h) ∧
    (∀ T (r : (Fin T → V) → ℝ) (a : Fin T → V), r a - logRatioValue π πref β v T a =
      β * Real.log ((optimalSeqLaw πref β T r a).toReal / (seqLaw π T a).toReal) +
        optimalSeqValue πref β T r - v) ∧
    ∀ T, seqLaw π T = optimalSeqLaw πref β T (logRatioValue π πref β v T) ∧
      optimalSeqValue πref β T (logRatioValue π πref β v T) = v := by
  refine ⟨fun t h => by rw [logRatioValue, sum_tokenLogRatio_eq hπ hπref], fun t h => ?_,
    fun T r a => terminal_error_eq hπ hπref hβ v T r a, fun T =>
      ⟨(tilted_terminal hπ hπref hβ v T).2, ?_⟩⟩
  swap
  · rw [optimalSeqValue, (tilted_terminal hπ hπref hβ v T).1, Real.log_exp]
    field_simp
  have hterm : ∀ a, (πref t h a).toReal * Real.exp (logRatioValue π πref β v (t + 1)
      (Fin.snoc (α := fun _ => V) h a) / β) =
      Real.exp (logRatioValue π πref β v t h / β) * (π t h a).toReal := by
    intro a
    have hp := ENNReal.toReal_pos (hπ t h a) (PMF.apply_ne_top _ _)
    have hq := ENNReal.toReal_pos (hπref t h a) (PMF.apply_ne_top _ _)
    rw [logRatioValue_snoc hπ hπref, add_div, mul_div_cancel_left₀ _ hβ, Real.exp_add,
      Real.exp_log (div_pos hp hq)]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, sum_toReal_eq_one, mul_one,
    Real.log_exp]
  field_simp

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **The terminal error of the log-ratio values controls the distance to the optimal law, and
its mean square under any law is a variance plus a squared bias.** Let $V$ be a finite vocabulary,
every subset of which is measurable, and let $\pi$ and $\pi_{\mathrm{ref}}$ be autoregressive
policies with positive next-token probabilities $\pi(a \mid h)$ and $\pi_{\mathrm{ref}}(a \mid h)$
for every prefix $h \in V^t$ and token $a$; for an integer $T \ge 0$, let $\pi_T$ and
$\pi_{\mathrm{ref}, T}$ be the laws of the sequences of $T$ tokens, so that
$\pi_T(a) = \prod_{i<T} \pi(a_i \mid a_0, \dots, a_{i-1})$. Let $\beta > 0$, $v$ a real number,
$r : V^T \to \mathbb{R}$ a reward, $Z = \sum_{a \in V^T} \pi_{\mathrm{ref}, T}(a)\, e^{r(a)/\beta}$,
$\pi^*(a) = \pi_{\mathrm{ref}, T}(a)\, e^{r(a)/\beta} / Z$ the optimal law of KL-regularized reward
maximization over the sequences of $T$ tokens and $V^* = \beta \log Z$ its value. Let
$Q_T(a) = v + \beta \sum_{i<T} \log(\pi(a_i \mid a_{<i}) / \pi_{\mathrm{ref}}(a_i \mid a_{<i}))$,
let $e(a) = r(a) - Q_T(a)$ be the terminal error, $L(a) = \log(\pi^*(a) / \pi_T(a))$, and let
$\mathrm{KL}$ be the Kullback–Leibler divergence of the laws, as a real number. Then:

1. if $m \le e(a) \le M$ for every sequence $a$, then $m \le V^* - v \le M$,
   $\beta\,\bigl(\mathrm{KL}(\pi^* \,\|\, \pi_T) + \mathrm{KL}(\pi_T \,\|\, \pi^*)\bigr)
   \le \min\bigl(M - m, (M - m)^2 / (4 \beta)\bigr)$, and the objective of $\pi$ satisfies
   $\sum_a \pi_T(a)\, r(a) - \beta\, \mathrm{KL}(\pi_T \,\|\, \pi_{\mathrm{ref}, T})
   \ge V^* - \min\bigl(M - m, (M - m)^2 / (8 \beta)\bigr)$;
2. $e(a) = 0$ for every sequence $a$ if and only if $\pi_T = \pi^*$ and $v = V^*$;
3. for every probability mass function $\nu$ on $V^T$, with $\bar L = \sum_a \nu(a) L(a)$,
   $\sum_a \nu(a)\, e(a)^2 = \beta^2 \sum_a \nu(a) (L(a) - \bar L)^2 + (V^* - v + \beta \bar L)^2$;
4. for every probability mass function $\nu$ on $V^T$ with $\nu(a) > 0$ for every $a$,
   $\sum_a \nu(a)\, e(a)^2 = 0$ if and only if $\pi_T = \pi^*$ and $v = V^*$.

Source: item 2 is in [T. Cohen, D. W. Zhang, K. Zheng, Y. Tang, R. Munos and G. Synnaeve, *Soft
Policy Optimization: Online Off-Policy RL for Sequence Models*, arXiv:2503.05453, 2025, Section
2.4][cohen2025soft] (not read; unverified), for policies with positive probabilities, so that the
log-ratios are finite: the terminal values equal the reward exactly when the policy is optimal and
$v = V^*$. Derived here: items 1, 3 and 4, with their proofs. -/
theorem logRatioValue_terminal_error_spec {π πref : (t : ℕ) → (Fin t → V) → PMF V}
    (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0) (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0)
    {β : ℝ} (hβ : 0 < β) {T : ℕ} (r : (Fin T → V) → ℝ) (v : ℝ) :
    (∀ m M : ℝ, (∀ a, m ≤ r a - logRatioValue π πref β v T a ∧
        r a - logRatioValue π πref β v T a ≤ M) →
      (m ≤ optimalSeqValue πref β T r - v ∧ optimalSeqValue πref β T r - v ≤ M) ∧
      β * ((klDiv (optimalSeqLaw πref β T r).toMeasure (seqLaw π T).toMeasure).toReal +
          (klDiv (seqLaw π T).toMeasure (optimalSeqLaw πref β T r).toMeasure).toReal) ≤
        min (M - m) ((M - m) ^ 2 / (4 * β)) ∧
      optimalSeqValue πref β T r - min (M - m) ((M - m) ^ 2 / (8 * β)) ≤
        ∑ a, (seqLaw π T a).toReal * r a -
          β * (klDiv (seqLaw π T).toMeasure (seqLaw πref T).toMeasure).toReal) ∧
    ((∀ a, r a = logRatioValue π πref β v T a) ↔
      seqLaw π T = optimalSeqLaw πref β T r ∧ v = optimalSeqValue πref β T r) ∧
    (∀ ν : PMF (Fin T → V),
      ∑ a, (ν a).toReal * (r a - logRatioValue π πref β v T a) ^ 2 =
        β ^ 2 * ∑ a, (ν a).toReal *
          (Real.log ((optimalSeqLaw πref β T r a).toReal / (seqLaw π T a).toReal) -
            ∑ a', (ν a').toReal *
              Real.log ((optimalSeqLaw πref β T r a').toReal / (seqLaw π T a').toReal)) ^ 2 +
        (optimalSeqValue πref β T r - v + β * ∑ a, (ν a).toReal *
          Real.log ((optimalSeqLaw πref β T r a).toReal / (seqLaw π T a).toReal)) ^ 2) ∧
    ∀ ν : PMF (Fin T → V), (∀ a, ν a ≠ 0) →
      (∑ a, (ν a).toReal * (r a - logRatioValue π πref β v T a) ^ 2 = 0 ↔
        seqLaw π T = optimalSeqLaw πref β T r ∧ v = optimalSeqValue πref β T r) := by
  classical
  have hp : ∀ a, 0 < (seqLaw π T a).toReal := seqLaw_toReal_pos hπ T
  have hspos : ∀ a, 0 < (optimalSeqLaw πref β T r a).toReal := fun a => by
    refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
    rw [optimalSeqLaw, Ne, optimalPolicy_eq_zero_iff]
    exact (ENNReal.toReal_pos_iff.1 (seqLaw_toReal_pos hπref T a)).1.ne'
  set πs := optimalSeqLaw πref β T r with hπs
  set c := optimalSeqValue πref β T r - v with hc
  set L : (Fin T → V) → ℝ := fun a => Real.log ((πs a).toReal / (seqLaw π T a).toReal) with hL
  have he : ∀ a, r a - logRatioValue π πref β v T a = β * L a + c := fun a => by
    rw [terminal_error_eq hπ hπref hβ.ne' v T r a, hc, add_sub_assoc]
  -- the divergences through `L`
  have hKL1 : (klDiv πs.toMeasure (seqLaw π T).toMeasure).toReal = ∑ a, (πs a).toReal * L a :=
    toReal_klDiv_toMeasure fun a h => absurd h (ENNReal.toReal_pos_iff.1 (hp a)).1.ne'
  have hKL2 : (klDiv (seqLaw π T).toMeasure πs.toMeasure).toReal =
      -∑ a, (seqLaw π T a).toReal * L a := by
    rw [toReal_klDiv_toMeasure fun a h => absurd h (ENNReal.toReal_pos_iff.1 (hspos a)).1.ne',
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (seqLaw π T a).toReal / (πs a).toReal =
      ((πs a).toReal / (seqLaw π T a).toReal)⁻¹ from (inv_div _ _).symm, Real.log_inv]
    ring
  have hk1 : 0 ≤ ∑ a, (πs a).toReal * L a := hKL1 ▸ ENNReal.toReal_nonneg
  have hk2 : 0 ≤ -∑ a, (seqLaw π T a).toReal * L a := hKL2 ▸ ENNReal.toReal_nonneg
  have havg : ∀ μ : PMF (Fin T → V),
      ∑ a, (μ a).toReal * (β * L a + c) = β * ∑ a, (μ a).toReal * L a + c := fun μ => by
    have e : ∀ a, (μ a).toReal * (β * L a + c) = β * ((μ a).toReal * L a) + c * (μ a).toReal :=
      fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_toReal_eq_one, mul_one]
  -- the objective of `π`
  have hobj : ∑ a, (seqLaw π T a).toReal * r a -
      β * (klDiv (seqLaw π T).toMeasure (seqLaw πref T).toMeasure).toReal =
      optimalSeqValue πref β T r - β * (klDiv (seqLaw π T).toMeasure πs.toMeasure).toReal := by
    rw [toReal_klDiv_toMeasure fun a h => absurd h
      (ENNReal.toReal_pos_iff.1 (seqLaw_toReal_pos hπref T a)).1.ne']
    exact sub_eq_log_partitionFunction_sub_klDiv (fun q : Unit × (Fin T → V) => r q.2)
      (fun _ => seqLaw πref T) hβ.ne' () fun a h => absurd h
        (ENNReal.toReal_pos_iff.1 (seqLaw_toReal_pos hπref T a)).1.ne'
  -- stability
  have hstab : ∀ m M : ℝ, (∀ a, m ≤ r a - logRatioValue π πref β v T a ∧
      r a - logRatioValue π πref β v T a ≤ M) →
      (m ≤ c ∧ c ≤ M) ∧
      β * ((klDiv πs.toMeasure (seqLaw π T).toMeasure).toReal +
          (klDiv (seqLaw π T).toMeasure πs.toMeasure).toReal) ≤
        min (M - m) ((M - m) ^ 2 / (4 * β)) ∧
      optimalSeqValue πref β T r - min (M - m) ((M - m) ^ 2 / (8 * β)) ≤
        ∑ a, (seqLaw π T a).toReal * r a -
          β * (klDiv (seqLaw π T).toMeasure (seqLaw πref T).toMeasure).toReal := by
    intro m M hb
    have h1 := le_sum_mul (seqLaw π T) fun a => (he a ▸ hb a).1
    have h2 := sum_mul_le πs fun a => (he a ▸ hb a).2
    rw [havg] at h1 h2
    have g1 := mul_nonneg hβ.le hk1
    have g2 := mul_nonneg hβ.le hk2
    -- each divergence through the misestimated-reward bound, `π_T` being tilted by `Q_T`
    have hid : optimalPolicy (fun q : Unit × (Fin T → V) => logRatioValue π πref β v T q.2)
        (fun _ => seqLaw πref T) β () = seqLaw π T :=
      ((tilted_terminal hπ hπref hβ.ne' v T).2).symm
    have hs' : optimalPolicy (fun q : Unit × (Fin T → V) => r q.2) (fun _ => seqLaw πref T) β () =
        πs := rfl
    have hA := (promptObjective_optimalPolicy_sub_le (fun q : Unit × (Fin T → V) => r q.2)
      (fun q : Unit × (Fin T → V) => logRatioValue π πref β v T q.2) (fun _ => seqLaw πref T) hβ
      () (a := -M) (b := -m) fun y _ => by
        obtain ⟨hb1, hb2⟩ := hb y
        change -M ≤ logRatioValue π πref β v T y - r y ∧ logRatioValue π πref β v T y - r y ≤ -m
        constructor <;> linarith).2.2
    have hB := (promptObjective_optimalPolicy_sub_le
      (fun q : Unit × (Fin T → V) => logRatioValue π πref β v T q.2)
      (fun q : Unit × (Fin T → V) => r q.2) (fun _ => seqLaw πref T) hβ () (a := m) (b := M)
      fun y _ => hb y).2.2
    rw [hid, hs', show -m - -M = M - m by ring] at hA
    rw [hid, hs'] at hB
    have hA2 := hA.trans (min_le_right _ _)
    have hB2 := hB.trans (min_le_right _ _)
    have h48 : (M - m) ^ 2 / (4 * β) = 2 * ((M - m) ^ 2 / (8 * β)) := by
      field_simp
      ring
    refine ⟨⟨by nlinarith, by nlinarith⟩, le_min ?_ ?_, ?_⟩
    · rw [hKL1, hKL2]
      nlinarith
    · linarith
    · rw [hobj]
      linarith
  -- the divergence vanishes only at the optimal law
  have heq : (klDiv (seqLaw π T).toMeasure πs.toMeasure).toReal = 0 → seqLaw π T = πs := by
    intro h
    have hfin : klDiv (seqLaw π T).toMeasure πs.toMeasure ≠ ⊤ :=
      klDiv_ne_top (toMeasure_absolutelyContinuous fun a h' =>
        absurd h' (ENNReal.toReal_pos_iff.1 (hspos a)).1.ne') Integrable.of_finite
    rcases (ENNReal.toReal_eq_zero_iff _).1 h with h' | h'
    · exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h')
    · exact absurd h' hfin
  -- exactness
  have hexact : (∀ a, r a = logRatioValue π πref β v T a) ↔
      seqLaw π T = πs ∧ v = optimalSeqValue πref β T r := by
    constructor
    · intro h0
      obtain ⟨⟨hc1, hc2⟩, hk, -⟩ := hstab 0 0 fun a => by rw [h0 a, sub_self]; simp
      replace hk := hk.trans (min_le_left _ _)
      have k1 : 0 ≤ (klDiv πs.toMeasure (seqLaw π T).toMeasure).toReal := ENNReal.toReal_nonneg
      have k2 : 0 ≤ (klDiv (seqLaw π T).toMeasure πs.toMeasure).toReal := ENNReal.toReal_nonneg
      refine ⟨heq ?_, by linarith⟩
      nlinarith [mul_nonneg hβ.le k1, mul_nonneg hβ.le k2]
    · rintro ⟨h1, h2⟩ a
      have hc0 : c = 0 := by rw [hc, ← h2]; ring
      have h := he a
      simp only [hL] at h
      rw [h1, div_self (hspos a).ne', Real.log_one, hc0] at h
      linarith
  -- the mean square
  have hsq : ∀ ν : PMF (Fin T → V),
      ∑ a, (ν a).toReal * (r a - logRatioValue π πref β v T a) ^ 2 =
        β ^ 2 * ∑ a, (ν a).toReal * (L a - ∑ a', (ν a').toReal * L a') ^ 2 +
        (c + β * ∑ a, (ν a).toReal * L a) ^ 2 := fun ν => by
    simp only [he]
    exact sum_mul_sq_eq ν L β c
  refine ⟨hstab, hexact, hsq, fun ν hν => ⟨fun h0 => hexact.1 fun a => ?_, fun h => ?_⟩⟩
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).1 h0 a (Finset.mem_univ a)
    have hνa : 0 < (ν a).toReal := ENNReal.toReal_pos (hν a) (PMF.apply_ne_top _ _)
    have hsq0 := (mul_eq_zero.1 hterm).resolve_left hνa.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq0
    linarith
  · have h0 := hexact.2 h
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← h0 a, sub_self]
    ring

end Cslib.MachineLearning.TokenLevelKL
