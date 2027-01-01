/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.TDLambdaEquivalence
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
import CSLibExt.MachineLearning.Discriminative.LogisticRegression
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Ring.GeomSum

/-!
# Generalized advantage estimates with one reward at the end and no discount, on long answers

A policy writes an answer of $T$ tokens; a verifier pays a reward $R$ after the last token and
nothing before; a critic gives values $V(s_k)$ to the states $s_0, \dots, s_{T-1}$, and the value of
the end state $s_T$ is $0$. With no discount ($\gamma = 1$), the temporal differences are
$\delta_k = r_k + V(s_{k+1}) - V(s_k)$, with $r_k = R$ if $k + 1 = T$ and $r_k = 0$ otherwise, and
the generalized advantage estimate of token $t$ with parameter $\lambda$ is
$\hat A_t = \sum_{t \le k < T} \lambda^{k - t} \delta_k$. How much of the reward reaches the early
tokens of a long answer, and what does $\lambda$ do to the length of the answers?

* `endRewardAdvantage`: the estimate $\hat A_t$, with the temporal differences of TD($\lambda$); it
  is $0$ when $t \ge T$.
* `endRewardAdvantage_eq`: for every real $\lambda$, every critic with $V(s_T) = 0$ and every token
  $t < T$, the estimate is $\lambda^{T - t - 1} R - V(s_t) + (1 - \lambda) S_t$, with
  $S_t = \sum_{m < T - t - 1} \lambda^m V(s_{t + m + 1})$.
* `endRewardAdvantage_const`: for every real $\lambda$, a critic equal to $c$ on
  $s_0, \dots, s_{T-1}$ and to $0$ at the end, and every token $t < T$,
  $\hat A_t = \lambda^{T - t - 1}(R - c)$.
* `endRewardAdvantage_update`: for a finite family of trajectories with real weights $p$, the same
  length $T$, a critic equal to $0$ at every end state, rewards $R$ and scores $g$ at a token
  $t < T$ in a real vector space: for every real $\lambda$, if the critic depends only on the
  position and the scores have weighted sum $0$, the weighted update $\sum p \hat A_t g$ is
  $\lambda^{T - t - 1} \sum p R g$; if the scores have weighted sum $0$ against every function of
  the state at token $t$, the weighted update with $\lambda = 1$ is $\sum p R g$ for every critic.
* `stopScore`, `hasDerivAt_log_sigmoid`: at a token $t < T$, the scores of a decision to stop with
  probability $q = \sigma(\theta)$, $1 - q$ for stopping and $-q$ for going on, which are the
  derivatives in $\theta$ of $\log \sigma(\theta)$ and $\log(1 - \sigma(\theta))$.
* `stop_drift`: for a stop decision at every token with probability $0 < q \le 1$, so that the
  length is $k + 1$ with probability $q(1 - q)^k$, rewards independent of the length with real
  weights of sum $1$ and weighted mean $\bar R$, a critic equal to $c$ before the end and to $0$ at
  the end, and $0 \le \lambda \le 1$, the weighted update of the stop logit per answer, its expected
  update when the weights are nonnegative, is
  $(\bar R - c)(1 - q)(1 - \lambda)/(1 - \lambda + \lambda q)$. For $q = 1$ the formula is an
  algebraic endpoint: no real logit $\theta$ has $\sigma(\theta) = 1$.
* `tendsto_firstTokenWeight`: for $\alpha > 0$, $(1 - 1/(\alpha T))^{T - 1} \to e^{-1/\alpha}$.

**Reading.** With a reward $R$ at the end of $T$ tokens, $V(s_T) = 0$ and $\gamma = 1$, the estimate
of every token $t < T$ carries the reward with the weight $\lambda^{T - t - 1}$. For finitely many
trajectories of a common length $T$, a critic that depends only on the position and scores of
weighted sum $0$, the weighted update of a token $t < T$ is exactly $\lambda^{T - t - 1}$ times the
update with the reward alone; with $\lambda = 1$ and scores of weighted sum $0$ against every
function of the state at token $t$, every critic leaves the weighted update unchanged. With a stop
decision at every token with probability $0 < q \le 1$, rewards independent of the length, a critic
$c$ before the end and $0$ at the end, and $0 \le \lambda \le 1$, the weighted update of the stop
logit per answer is $(\bar R - c)(1 - q)(1 - \lambda)/(1 - \lambda + \lambda q)$: it is $0$ when
$\lambda = 1$, and a test gives $-1/6$ for $q = \lambda = 1/2$, $\bar R = 1/2$ and $c = 1$. For
$\lambda = 0.95$ the first of $1000$ tokens receives the reward with the weight $0.95^{999}$, below
$10^{-22}$; for $\alpha > 0$ and $\lambda_T = 1 - 1/(\alpha T)$ the weight of the first token tends
to $e^{-1/\alpha}$.

## References

* J. Schulman, P. Moritz, S. Levine, M. I. Jordan and P. Abbeel, *High-Dimensional Continuous
  Control Using Generalized Advantage Estimation*, International Conference on Learning
  Representations (ICLR), 2016.
* Y. Yuan, Y. Yue, R. Zhu, T. Fan and L. Yan, *What's Behind PPO's Collapse in Long-CoT? Value
  Optimization Holds the Secret*, preprint, 2025.
* Y. Yue et al., *VAPO: Efficient and Reliable Reinforcement Learning for Advanced Reasoning Tasks*,
  preprint, 2025.
-/

@[expose] public section

open Finset Filter Topology
open Cslib.Algorithms.Lean.MarkovDecision.TDLambda (tdError nStepReturn lambdaReturn
  lambdaReturn_forward_backward)
open ProbabilityTheory (geometricTrialsPMF hasSum_geometricTrialsPMF)

namespace Cslib.MachineLearning.VerifiableRewards

variable {S : Type*}

/-- **Generalized advantage estimate with a reward at the end and no discount.** For a critic $V$ on
states, states $s_0, s_1, \dots$, a length $T$, a reward $R$ paid after the last token, a parameter
$\lambda$ and a token $t$, the estimate is $\hat A_t = \sum_{t \le k < T} \lambda^{k - t} \delta_k$,
with the temporal differences $\delta_k = r_k + V(s_{k+1}) - V(s_k)$ of TD($\lambda$) for the
discount $1$ and the rewards $r_k = R$ if $k + 1 = T$ and $r_k = 0$ otherwise. The sum is empty, and
the estimate is $0$, when $t \ge T$.

Source: the generalized advantage estimate of J. Schulman, P. Moritz, S. Levine, M. I. Jordan and P.
Abbeel, *High-Dimensional Continuous Control Using Generalized Advantage Estimation*, International
Conference on Learning Representations (ICLR), 2016, with $\gamma = 1$ and one reward at the end. -/
noncomputable def endRewardAdvantage (lam R : ℝ) (V : S → ℝ) (s : ℕ → S) (T t : ℕ) : ℝ :=
  ∑ k ∈ Ico t T, lam ^ (k - t) * tdError V 1 s (fun k => if k + 1 = T then R else 0) k

/-- **With a reward $R$ at the end, $V(s_T) = 0$ and $\gamma = 1$, the estimate of every token
$t < T$ carries the reward with the weight $\lambda^{T - t - 1}$.** For every real $\lambda$, every
critic $V$ with $V(s_T) = 0$ and every token $t < T$,
$$\hat A_t = \lambda^{T - t - 1} R - V(s_t) + (1 - \lambda) S_t,$$
where $S_t = \sum_{m < T - t - 1} \lambda^m V(s_{t + m + 1})$.

Source: the estimate as the $\lambda$-weighted average of the multistep returns minus $V(s_t)$, the
multistep representation of J. Schulman, P. Moritz, S. Levine, M. I. Jordan and P. Abbeel,
*High-Dimensional Continuous Control Using Generalized Advantage Estimation*, International
Conference on Learning Representations (ICLR), 2016, written here for $\gamma = 1$ and one reward at
the end. For $0 < \lambda < 1$, the attenuation of the reward by $\lambda^{T - t - 1}$ along long
answers is pointed out by Y. Yuan, Y. Yue, R. Zhu, T. Fan and L. Yan, *What's Behind PPO's Collapse
in Long-CoT? Value Optimization Holds the Secret*, preprint, 2025. -/
theorem endRewardAdvantage_eq (lam R : ℝ) (V : S → ℝ) (s : ℕ → S) {T t : ℕ} (ht : t < T)
    (hV : V (s T) = 0) :
    endRewardAdvantage lam R V s T t = lam ^ (T - t - 1) * R - V (s t) +
      (1 - lam) * ∑ m ∈ range (T - t - 1), lam ^ m * V (s (t + m + 1)) := by
  classical
  -- The estimate is the λ-return minus the value of the state, by the forward view of TD(λ).
  have hfwd :=
    (lambdaReturn_forward_backward V 1 lam s (fun k => if k + 1 = T then R else 0) T).2.1 t
  simp only [one_mul] at hfwd
  rw [endRewardAdvantage, ← hfwd, lambdaReturn]
  -- The returns that stop before the end carry no reward; the return to the end carries `R`.
  obtain ⟨d, rfl⟩ : ∃ d, T = t + d + 1 := ⟨T - t - 1, by omega⟩
  have hd : t + d + 1 - t - 1 = d := by omega
  have hd' : t + d + 1 - t = d + 1 := by omega
  rw [hd, hd']
  have hn : ∀ m ∈ range d, nStepReturn V 1 s (fun k => if k + 1 = t + d + 1 then R else 0) t
      (m + 1) = V (s (t + m + 1)) := fun m hm => by
    have := mem_range.1 hm
    rw [nStepReturn, sum_eq_zero fun k hk => by
      rw [ite_eq_right (by have := mem_range.1 hk; omega), mul_zero]]
    simp [add_assoc]
  have hlast : nStepReturn V 1 s (fun k => if k + 1 = t + d + 1 then R else 0) t (d + 1) = R := by
    rw [nStepReturn, sum_range_succ, sum_eq_zero fun k hk => by
      rw [ite_eq_right (by have := mem_range.1 hk; omega), mul_zero], ite_eq_left (by omega),
      show t + (d + 1) = t + d + 1 by omega, hV]
    simp
  rw [sum_congr rfl fun m hm => by rw [hn m hm], hlast]
  ring

/-- **With a reward $R$ at the end, $\gamma = 1$ and a critic equal to $c$ before the end and to $0$
at the end, the estimate of every token $t < T$ is $\lambda^{T - t - 1}(R - c)$.** For every real
$\lambda$, a critic with $V(s_k) = c$ for $k < T$ and $V(s_T) = 0$, and a token $t < T$,
$\hat A_t = \lambda^{T - t - 1}(R - c)$.

Source: derived here. -/
theorem endRewardAdvantage_const (lam R c : ℝ) (V : S → ℝ) (s : ℕ → S) {T t : ℕ} (ht : t < T)
    (hV : V (s T) = 0) (hc : ∀ k, k < T → V (s k) = c) :
    endRewardAdvantage lam R V s T t = lam ^ (T - t - 1) * (R - c) := by
  rw [endRewardAdvantage_eq lam R V s ht hV, hc t ht,
    Finset.sum_congr rfl fun m hm => by rw [hc (t + m + 1) (by have := mem_range.1 hm; omega)],
    ← Finset.sum_mul, mul_comm (∑ m ∈ range (T - t - 1), lam ^ m) c, ← mul_assoc,
    mul_comm (1 - lam) c, mul_assoc, mul_neg_geom_sum]
  ring

/-- **For finitely many trajectories of a common length $T$, with rewards at the end, a critic equal
to $0$ at the end states and $\gamma = 1$, with a critic of the position the weighted update of a
token $t < T$ is $\lambda^{T - t - 1}$ times the update with the reward alone when the scores have
weighted sum $0$, and with $\lambda = 1$ every critic gives the update with the reward alone when
the scores have weighted sum $0$ against every function of the state at token $t$.** Let finitely
many trajectories $\omega$ of the same length $T$ have real weights $p(\omega)$, states $s_\omega$,
rewards $R(\omega)$ at the end and scores $g(\omega)$ of token $t < T$ in a real vector space, and
let $V(s_\omega(T)) = 0$ for every $\omega$. Then:
1. for every real $\lambda$, if $V(s_\omega(k)) = v(k)$ for all $\omega$ and $k < T$ and
   $\sum_\omega p(\omega) g(\omega) = 0$, then $\sum_\omega p(\omega) \hat A_t(\omega) g(\omega)$
   equals $\lambda^{T - t - 1} \sum_\omega p(\omega) R(\omega) g(\omega)$;
2. if $\sum_\omega p(\omega) h(s_\omega(t)) g(\omega) = 0$ for every function $h$ of the state at
   token $t$, then, for $\lambda = 1$,
   $\sum_\omega p(\omega) \hat A_t(\omega) g(\omega) = \sum_\omega p(\omega) R(\omega) g(\omega)$.

The weights are real numbers and need not define an expectation. The conditions on the scores are
hypotheses of the statement; they do not follow from the common length $T$.

Source: item 2, the estimate $R - V(s_t)$ at $\lambda = 1$, a return minus a baseline, and its
reading in the policy gradient, are those of J. Schulman, P. Moritz, S. Levine, M. I. Jordan and P.
Abbeel, *High-Dimensional Continuous Control Using Generalized Advantage Estimation*, International
Conference on Learning Representations (ICLR), 2016. Derived here: the two identities for finitely
many trajectories with real weights. -/
theorem endRewardAdvantage_update {Ω E : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E]
    (p : Ω → ℝ) (R : Ω → ℝ) (V : S → ℝ) (s : Ω → ℕ → S) (g : Ω → E) {T t : ℕ} (ht : t < T)
    (hV : ∀ ω, V (s ω T) = 0) :
    (∀ lam (v : ℕ → ℝ), (∀ ω k, k < T → V (s ω k) = v k) → ∑ ω, p ω • g ω = 0 →
      ∑ ω, (p ω * endRewardAdvantage lam (R ω) V (s ω) T t) • g ω =
        lam ^ (T - t - 1) • ∑ ω, (p ω * R ω) • g ω) ∧
    ((∀ h : S → ℝ, ∑ ω, (p ω * h (s ω t)) • g ω = 0) →
      ∑ ω, (p ω * endRewardAdvantage 1 (R ω) V (s ω) T t) • g ω = ∑ ω, (p ω * R ω) • g ω) := by
  refine ⟨fun lam v hv hg => ?_, fun hg => ?_⟩
  · set C := -v t + (1 - lam) * ∑ m ∈ range (T - t - 1), lam ^ m * v (t + m + 1) with hC
    have hA : ∀ ω, endRewardAdvantage lam (R ω) V (s ω) T t = lam ^ (T - t - 1) * R ω + C :=
      fun ω => by
        rw [endRewardAdvantage_eq lam (R ω) V (s ω) ht (hV ω), hv ω t ht,
          Finset.sum_congr rfl fun m hm => by
            rw [hv ω (t + m + 1) (by have := mem_range.1 hm; omega)]]
        ring
    simp only [hA, mul_add, add_smul, Finset.sum_add_distrib]
    rw [Finset.smul_sum]
    have h0 : ∑ ω, (p ω * C) • g ω = C • ∑ ω, p ω • g ω := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun ω _ => by rw [smul_smul, mul_comm]
    rw [h0, hg, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun ω _ => by rw [smul_smul]; ring_nf
  · have hA : ∀ ω, endRewardAdvantage 1 (R ω) V (s ω) T t = R ω - V (s ω t) := fun ω => by
      rw [endRewardAdvantage_eq 1 (R ω) V (s ω) ht (hV ω)]
      simp
    simp only [hA, mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [hg (fun x => V x), sub_zero]

/-- **Scores of a stop decision at a token $t < T$.** For a real number $q$, the stop probability
when $0 \le q \le 1$, a length $T$ and a token $t < T$, the score of the decision at token $t$ of an
answer of length $T$ is $1 - q$ if the answer stops there ($t + 1 = T$) and $-q$ if it goes on. For
$t \ge T$ the value is $-q$, with no decision behind it.

Source: introduced here, as notation. -/
noncomputable def stopScore (q : ℝ) (T t : ℕ) : ℝ := if t + 1 = T then 1 - q else -q

/-- **For every real $\theta$, the scores $1 - \sigma(\theta)$ and $-\sigma(\theta)$ of a stop
decision are the derivatives of $\log \sigma$ and $\log(1 - \sigma)$ at $\theta$.** The derivative
of $\log \sigma(\theta)$ is $1 - \sigma(\theta)$ and the derivative of $\log(1 - \sigma(\theta))$ is
$-\sigma(\theta)$, where $\sigma$ is the logistic function.

Source: derived here, from the derivative $\sigma(z) - y$ of the log-loss of logistic regression
with the labels $y = 1$ and $y = 0$. -/
theorem hasDerivAt_log_sigmoid (θ : ℝ) :
    HasDerivAt (fun x => Real.log (Real.sigmoid x)) (1 - Real.sigmoid θ) θ ∧
      HasDerivAt (fun x => Real.log (1 - Real.sigmoid x)) (-Real.sigmoid θ) θ := by
  open Cslib.MachineLearning.LogisticRegression in
  -- The two logarithms are minus the log-losses of the labels true and false.
  have e : ∀ y : Bool, (-logLoss y : ℝ → ℝ) =
      fun x => Real.log (if y then Real.sigmoid x else 1 - Real.sigmoid x) := fun y =>
    funext fun x => by
      rw [Pi.neg_apply, logLoss_eq_neg_log, bernoulliDist_weights, unitInterval.coe_sigmoid,
        neg_neg]
  open Cslib.MachineLearning.LogisticRegression in
  constructor
  · have h := (hasDerivAt_logLoss true θ).neg
    rw [e true] at h
    simpa [ind] using h
  · have h := (hasDerivAt_logLoss false θ).neg
    rw [e false] at h
    simpa [ind] using h

-- The series `∑ r ^ k (1 + λ + ⋯ + λ ^ (k - 1))`, for `0 ≤ r < 1` and `0 ≤ λ ≤ 1`.
private lemma hasSum_geom_mul_geomSum {r lam : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) :
    HasSum (fun k : ℕ => r ^ k * ∑ j ∈ range k, lam ^ j) (r / ((1 - r) * (1 - r * lam))) := by
  rcases hl1.lt_or_eq with hl | rfl
  · have h1 := hasSum_geometric_of_lt_one hr0 hr1
    have h2 := hasSum_geometric_of_lt_one (mul_nonneg hr0 hl0)
      (lt_of_le_of_lt (mul_le_of_le_one_right hr0 hl1) hr1)
    have h := (h1.sub h2).div_const (1 - lam)
    have hl' : lam - 1 ≠ 0 := by linarith
    have hr' : 1 - r ≠ 0 := by linarith
    have hrl : 1 - r * lam ≠ 0 := by nlinarith
    convert h using 1
    · funext k
      rw [geom_sum_eq hl.ne, mul_pow]
      field_simp
      ring
    · field_simp
      ring
  · have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    convert h using 1
    · funext k
      simp [mul_comm]
    · rw [mul_one, sq]

/-- **For a stop probability $0 < q \le 1$ at every token, rewards independent of the length with
real weights of sum $1$ and weighted mean $\bar R$, a critic equal to $c$ before the end and to $0$
at the end, $\gamma = 1$ and $0 \le \lambda \le 1$, the weighted update of the stop logit per
answer, its expected update when the weights are nonnegative, is
$(\bar R - c)(1 - q)(1 - \lambda)/(1 - \lambda + \lambda q)$.** Let the answer stop after each token
with probability $0 < q \le 1$, so that its length is $k + 1$ with probability $q(1 - q)^k$, the
geometric law, let the reward at the end be $\rho(o)$ for an outcome $o$ independent of the length,
with real weights $w$ of sum $1$, a law when they are nonnegative, let the critic be $c$ before the
end and $0$ at the end, with $\gamma = 1$, and let $0 \le \lambda \le 1$. Then the series
$\sum_k q(1 - q)^k \sum_o w(o) \sum_{t \le k} \hat A_t \, \mathrm{score}_t$ converges to
$(\bar R - c)(1 - q)(1 - \lambda)/(1 - \lambda + \lambda q)$, where $\bar R = \sum_o w(o) \rho(o)$
and the scores are those of the stop decisions. For $q = 1$ every answer has one token and the
series sums to $0$; no real logit $\theta$ has $\sigma(\theta) = 1$, so this case is the algebraic
endpoint of the formula.

Source: derived here. -/
theorem stop_drift {q lam c : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {O : Type*} [Fintype O] {w ρ : O → ℝ} (hw : ∑ o, w o = 1) :
    HasSum (fun k : ℕ => geometricTrialsPMF q (k + 1) * ∑ o, w o * ∑ t ∈ range (k + 1),
        endRewardAdvantage lam (ρ o) (fun x : ℕ => if x < k + 1 then c else 0) id (k + 1) t *
          stopScore q (k + 1) t)
      ((∑ o, w o * ρ o - c) * (1 - q) * (1 - lam) / (1 - lam + lam * q)) := by
  have hgeom : ∀ k : ℕ, geometricTrialsPMF q (k + 1) = (1 - q) ^ k * q := fun k => by
    simp [geometricTrialsPMF, mul_comm]
  simp only [hgeom]
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - q := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  -- the inner sums
  have hS : ∀ k : ℕ, ∑ t ∈ range k, lam ^ (k - t) = lam * ∑ j ∈ range k, lam ^ j := fun k => by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show k - (k - 1 - j) = j + 1 by omega, pow_succ, mul_comm]
  have hinner : ∀ (k : ℕ) (ρ' : ℝ), ∑ t ∈ range (k + 1),
      endRewardAdvantage lam ρ' (fun x : ℕ => if x < k + 1 then c else 0) id (k + 1) t *
        stopScore q (k + 1) t = (ρ' - c) * ((1 - q) - q * lam * ∑ j ∈ range k, lam ^ j) := by
    intro k ρ'
    have hadv : ∀ t ∈ range (k + 1), endRewardAdvantage lam ρ' (fun x : ℕ => if x < k + 1 then c
        else 0) id (k + 1) t = lam ^ (k - t) * (ρ' - c) := fun t ht => by
      rw [endRewardAdvantage_const lam ρ' c _ id (mem_range.1 ht) (by simp)
        (fun x hx => by simp [hx])]
      congr 2
      omega
    rw [Finset.sum_congr rfl fun t ht => by rw [hadv t ht], sum_range_succ]
    have hlast : stopScore q (k + 1) k = 1 - q := by simp [stopScore]
    have hrest : ∀ t ∈ range k, lam ^ (k - t) * (ρ' - c) * stopScore q (k + 1) t =
        (ρ' - c) * (-q) * lam ^ (k - t) := fun t ht => by
      have := mem_range.1 ht
      rw [stopScore, ite_eq_right (by omega)]
      ring
    rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum, hS, hlast, Nat.sub_self, pow_zero]
    ring
  have hER : ∀ k : ℕ, ∑ o, w o * ((ρ o - c) * ((1 - q) - q * lam * ∑ j ∈ range k, lam ^ j)) =
      (∑ o, w o * ρ o - c) * ((1 - q) - q * lam * ∑ j ∈ range k, lam ^ j) := fun k => by
    simp only [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, hw]
    ring
  have hterm : ∀ k : ℕ, (1 - q) ^ k * q * ∑ o, w o * ∑ t ∈ range (k + 1),
      endRewardAdvantage lam (ρ o) (fun x : ℕ => if x < k + 1 then c else 0) id (k + 1) t *
        stopScore q (k + 1) t =
      (∑ o, w o * ρ o - c) * ((1 - q) * (q * r ^ k) -
        q ^ 2 * lam * (r ^ k * ∑ j ∈ range k, lam ^ j)) := fun k => by
    simp only [hinner, hER, hr]
    ring
  simp only [hterm]
  -- The geometric law of the length has total mass `1`.
  have h1 : HasSum (fun k : ℕ => q * r ^ k) 1 := by
    have := (hasSum_nat_add_iff' 1).2 (hasSum_geometricTrialsPMF hq0 hq1)
    simpa [geometricTrialsPMF, hr] using this
  have h2 := hasSum_geom_mul_geomSum hr0 hr1 hl0 hl1
  have h := ((h1.mul_left (1 - q)).sub (h2.mul_left (q ^ 2 * lam))).mul_left (∑ o, w o * ρ o - c)
  convert h using 1
  have hden : 0 < 1 - lam + lam * q := by nlinarith
  have hrl : 1 - r * lam = 1 - lam + lam * q := by rw [hr]; ring
  rw [show 1 - r = q by rw [hr]; ring, hrl, hr]
  have hq' : q ≠ 0 := hq0.ne'
  have hd' : 1 - lam + lam * q ≠ 0 := hden.ne'
  generalize ∑ o, w o * ρ o = A
  have key : q ^ 2 * lam * ((1 - q) / (q * (1 - lam + lam * q))) =
      q * lam * (1 - q) / (1 - lam + lam * q) := by
    field_simp
  rw [key]
  have e : (1 - q) * 1 - q * lam * (1 - q) / (1 - lam + lam * q) =
      (1 - q) * ((1 - lam) / (1 - lam + lam * q)) := by
    rw [mul_one, ← mul_div_assoc, sub_eq_iff_eq_add, ← add_div, eq_div_iff hd']
    ring
  rw [e]
  ring

/-- **For $\alpha > 0$ and the parameter $\lambda_T = 1 - 1/(\alpha T)$, the weight
$\lambda_T^{T - 1}$ of the reward at the first of $T$ tokens tends to $e^{-1/\alpha}$ as
$T \to \infty$.** For $\alpha > 0$, $(1 - 1/(\alpha T))^{T - 1} \to e^{-1/\alpha}$ as
$T \to \infty$; with $\lambda_T = 1 - 1/(\alpha T)$ this is the weight $\lambda_T^{T - 1}$ of the
reward in the estimate of the first token of an answer of $T$ tokens.

Source: the parameter $\lambda_T = 1 - 1/(\alpha T)$ is that of Y. Yue et al., *VAPO: Efficient and
Reliable Reinforcement Learning for Advanced Reasoning Tasks*, preprint, 2025. Derived here: the
limit. -/
theorem tendsto_firstTokenWeight {α : ℝ} (hα : 0 < α) :
    Tendsto (fun T : ℕ => (1 - 1 / (α * T)) ^ (T - 1)) atTop (𝓝 (Real.exp (-1 / α))) := by
  have hlim := Real.tendsto_one_add_div_pow_exp (-1 / α)
  have hden : Tendsto (fun T : ℕ => 1 + (-1 / α) / T) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := -1 / α)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.const_add 1
  have h := hlim.div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (⌈1 / α⌉₊ + 1)] with T hT
  have hT1 : 1 ≤ T := by omega
  have hTα : 1 < α * T := by
    have h1 : 1 / α ≤ ⌈1 / α⌉₊ := Nat.le_ceil _
    have h2 : (⌈1 / α⌉₊ : ℝ) + 1 ≤ T := by exact_mod_cast hT.le
    have : 1 / α < T := by linarith
    rwa [div_lt_iff₀ hα, mul_comm] at this
  have hx : 1 + (-1 / α) / (T : ℝ) = 1 - 1 / (α * T) := by
    have : (T : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [hx]
  have hne : 1 - 1 / (α * (T : ℝ)) ≠ 0 := by
    have : 1 / (α * (T : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; exact hTα
    linarith
  rw [pow_sub₀ _ hne hT1, pow_one, div_eq_mul_inv]

end Cslib.MachineLearning.VerifiableRewards
