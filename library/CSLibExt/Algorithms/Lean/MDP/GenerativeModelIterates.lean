/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GenerativeModelPlanning
public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Tactic

/-!
# Model-based Q-value iteration and policy iteration from a generative model

A generative model draws $n$ independent next states from each state-action pair of a finite
discounted Markov decision process $M$ with rewards in $[0, 1]$; the empirical model $\hat M$ keeps
the rewards and replaces each transition row by the empirical frequencies.
`Simplex.measureReal_norm_optimalQ_empiricalMDP_sub_le` bounds the distance between the optimal
action values $\hat Q^*$ of $\hat M$ and those $Q^*$ of $M$. The planner does not compute $\hat Q^*$
exactly: it runs $k$ steps of Q-value iteration or of policy iteration in $\hat M$. How many samples
and iterations make the iterate $\varepsilon$-accurate?

**Setting.** $0 \le \gamma < 1$, $\beta = 1/(1 - \gamma)$, rewards in $[0, 1]$, and
$\lVert \cdot \rVert$ is the maximum over the state-action pairs. Q-value iteration starts from
action values $Q_0$ with entries in $[0, \beta]$ and applies the Bellman optimality operator; policy
iteration starts from a policy $\pi_0$ and alternates exact evaluation and greedy improvement.

* `norm_qBellman_iterate_sub_optimalQ_le`: after $k$ steps of Q-value iteration,
  $\lVert Q_k - Q^* \rVert \le \gamma^k \beta$.
* `norm_optimalQ_sub_qValue_policyIteration_le`: the action values of the policy $\pi_k$ of $k$
  steps of policy iteration are within $\gamma^{k+1} \beta$ of $Q^*$.
* `two_mul_pow_le_of_le_ceil`: for $0 < \gamma < 1$ and $\varepsilon > 0$, every
  $k \ge \lceil \log(2\beta/\varepsilon)/\log(1/\gamma) \rceil$ has
  $2\gamma^k \le \varepsilon(1 - \gamma)$.
* `measureReal_iterates_empiricalMDP_sub_le`: for $0 < \varepsilon < 1$, $\delta > 0$,
  $L = \log(3|S||A|/\delta)$, $n \ge 64 L \beta^3/\varepsilon^2$ samples per pair and
  $2\gamma^k \le \varepsilon(1 - \gamma)$, with probability at least $1 - \delta$ both the $k$-th
  Q-value iterate and the action values of the policy after $k - 1$ steps of policy iteration, the
  $k$-th action-value iterate of policy iteration, in $\hat M$ are within $\varepsilon$ of $Q^*$.

**Reading.** With $\gamma = 1/2$ and $\varepsilon = 1/2$, $\beta = 2$: $n \ge 2048 L$ samples per
pair and $k = 3$ iterations suffice, since $\lceil \log 8/\log 2 \rceil = 3$ (tests).

## References

* M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
  reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349.
-/

@[expose] public section

namespace CSLibExt.Algorithms.Lean.MDP.GenerativeModelIterates

open Cslib.Algorithms.Lean.MarkovDecision MeasureTheory

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

section Iterates

variable {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
include hM hγ0 hγ1 hr01

-- A weighted average of values in `[0, b]` lies in `[0, b]`.
omit [Fintype A] [Nonempty A] hγ0 hγ1 hr01 in
private lemma sum_prob_mul_mem (s : S) (a : A) {b : ℝ} {V : S → ℝ} (hV : ∀ y, V y ∈ Set.Icc 0 b) :
    ∑ y, M.prob s a y * V y ∈ Set.Icc 0 b := by
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hM.1 s a y) (hV y).1
  · calc ∑ y, M.prob s a y * V y ≤ ∑ y, M.prob s a y * b :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hV y).2 (hM.1 s a y)
      _ = b := by rw [← Finset.sum_mul, hM.2 s a, one_mul]

-- The box `[0, 1 / (1 - γ)]` is mapped into itself by the Q-form operator.
private lemma qBellman_mem {Q : S × A → ℝ} (hQ : ∀ p, Q p ∈ Set.Icc 0 (1 / (1 - γ))) (p : S × A) :
    qBellman M γ Q p ∈ Set.Icc 0 (1 / (1 - γ)) := by
  obtain ⟨s, a⟩ := p
  have h1γ : 0 < 1 - γ := by linarith
  have hmax : ∀ y, qMax Q y ∈ Set.Icc 0 (1 / (1 - γ)) := fun y =>
    ⟨(hQ (y, (‹Nonempty A›.some))).1.trans (Finset.le_sup' (fun b => Q (y, b))
      (Finset.mem_univ _)), Finset.sup'_le _ _ fun b _ => (hQ (y, b)).2⟩
  have hsum := sum_prob_mul_mem hM s a hmax
  rw [qBellman_apply]
  have hr := hr01 s a
  constructor
  · exact add_nonneg hr.1 (mul_nonneg hγ0 hsum.1)
  · have : M.reward s a + γ * ∑ y, M.prob s a y * qMax Q y ≤ 1 + γ * (1 / (1 - γ)) :=
      add_le_add hr.2 (mul_le_mul_of_nonneg_left hsum.2 hγ0)
    refine this.trans (le_of_eq ?_)
    field_simp
    ring

-- The optimal action values lie in `[0, 1 / (1 - γ)]`.
private lemma optimalQ_mem (p : S × A) : optimalQ M γ hM hγ0 hγ1 p ∈ Set.Icc 0 (1 / (1 - γ)) := by
  have hbox : ∀ k, ∀ p, (qBellman M γ)^[k] 0 p ∈ Set.Icc 0 (1 / (1 - γ)) := by
    intro k
    induction k with
    | zero =>
      intro p
      have h1γ : 0 < 1 - γ := by linarith
      exact ⟨le_rfl, by simp only [Function.iterate_zero, id, Pi.zero_apply]; positivity⟩
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply']
      exact qBellman_mem hM hγ0 hγ1 hr01 ih p
  have ht := ContractingWith.tendsto_iterate_fixedPoint (qBellman_contracting hM hγ0 hγ1) 0
  have htp := (continuous_apply p).continuousAt.tendsto.comp ht
  exact isClosed_Icc.mem_of_tendsto htp (Filter.Eventually.of_forall fun k => hbox k p)

/-- **For a stochastic MDP with rewards in [0, 1] and 0 ≤ γ < 1, k steps of Q-value iteration from
action values in [0, 1/(1 − γ)] are within γ^k/(1 − γ) of the optimal action values.** With
$\beta = 1/(1 - \gamma)$ and $T$ the Bellman optimality operator on action values, every $Q_0$ with
entries in $[0, \beta]$ has $\lVert T^k Q_0 - Q^* \rVert \le \gamma^k \beta$, as $T$ is a
$\gamma$-contraction and $Q^*$, like $Q_0$, has entries in $[0, \beta]$.

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
Lemma 1. -/
theorem norm_qBellman_iterate_sub_optimalQ_le {Q₀ : S × A → ℝ}
    (hQ₀ : ∀ p, Q₀ p ∈ Set.Icc 0 (1 / (1 - γ))) (k : ℕ) :
    ‖(qBellman M γ)^[k] Q₀ - optimalQ M γ hM hγ0 hγ1‖ ≤ γ ^ k / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  set Qs := optimalQ M γ hM hγ0 hγ1
  have hfix : (qBellman M γ)^[k] Qs = Qs :=
    Function.iterate_fixed (qBellman_optimalQ hM hγ0 hγ1) k
  have hlip := ((qBellman_contracting hM hγ0 hγ1).toLipschitzWith.iterate k).dist_le_mul Q₀ Qs
  rw [hfix, NNReal.coe_pow, Real.coe_toNNReal _ hγ0] at hlip
  have hd : dist Q₀ Qs ≤ 1 / (1 - γ) := by
    refine (dist_pi_le_iff (by positivity)).2 fun p => ?_
    rw [Real.dist_eq, abs_le]
    have h1 := hQ₀ p
    have h2 := optimalQ_mem hM hγ0 hγ1 hr01 p
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [← dist_eq_norm]
  calc dist ((qBellman M γ)^[k] Q₀) Qs ≤ γ ^ k * dist Q₀ Qs := hlip
    _ ≤ γ ^ k * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hd (pow_nonneg hγ0 k)
    _ = γ ^ k / (1 - γ) := by ring

-- The loss `V* - V^{π_k}` of `k` steps of policy iteration lies in `[0, γ^k / (1 - γ)]`: the
-- bound of approximate policy iteration with exact evaluation, from `V* - V^{π_0} ≤ 1 / (1 - γ)`.
private lemma optimalValue_sub_policyIteration_le (π₀ : S → A) (k : ℕ) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π₀) s ∧
      optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π₀) s ≤ γ ^ k / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  set Vs := optimalValue M γ hM hγ0 hγ1
  set μ : ℕ → S → A := fun k => policyIteration hM hγ0 hγ1 k π₀
  -- the bounds `0 ≤ V^π ≤ V* ≤ 1 / (1 - γ)`
  have hV0 : ∀ π : S → A, ∀ s, 0 ≤ policyValue M γ hM hγ0 hγ1 π s := by
    intro π
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 π fun s => ?_
    simp only [policyBellman, qValue, mul_zero, Finset.sum_const_zero, add_zero]
    exact (hr01 s (π s)).1
  have hVs : ∀ s, Vs s ≤ 1 / (1 - γ) := by
    intro s
    simp only [Vs]
    rw [← qMax_optimalQ hM hγ0 hγ1]
    exact Finset.sup'_le _ _ fun b _ => (optimalQ_mem hM hγ0 hγ1 hr01 (s, b)).2
  have hle : ∀ π : S → A, ∀ s, policyValue M γ hM hγ0 hγ1 π s ≤ Vs s :=
    fun π s => policyValue_le_optimalValue hM hγ0 hγ1 π s
  -- exact evaluation (`δ = 0`) and greedy improvement
  have hμ : ∀ k, policyBellman M γ (μ (k + 1)) (policyValue M γ hM hγ0 hγ1 (μ k)) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 (μ k)) := fun k => by
    simp only [μ, policyIteration, Function.iterate_succ_apply', improve]
    exact policyBellman_greedy _
  have h := optimalValue_sub_policyValue_approxPI_le hM hγ0 hγ1 (μ := μ)
    (J := fun k => policyValue M γ hM hγ0 hγ1 (μ k)) (δ := 0) (fun k s => by simp) hμ k s
  have hd : dist Vs (policyValue M γ hM hγ0 hγ1 (μ 0)) ≤ 1 / (1 - γ) := by
    refine (dist_pi_le_iff (by positivity)).2 fun s' => ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hle _ s'))]
    linarith [hV0 (μ 0) s', hVs s']
  refine ⟨sub_nonneg.2 (hle _ s), h.trans ?_⟩
  rw [mul_zero, zero_div, add_zero]
  calc γ ^ k * dist Vs (policyValue M γ hM hγ0 hγ1 (μ 0)) ≤ γ ^ k * (1 / (1 - γ)) :=
        mul_le_mul_of_nonneg_left hd (pow_nonneg hγ0 k)
    _ = γ ^ k / (1 - γ) := by ring

/-- **For a stochastic MDP with rewards in [0, 1] and 0 ≤ γ < 1, the action values of the policy of
k steps of policy iteration are within γ^(k+1)/(1 − γ) of the optimal action values.** Let $\pi_k$
be the policy after $k$ improvement steps from any $\pi_0$, with value $V^{\pi_k}$ and action values
$Q^{\pi_k}(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V^{\pi_k}(y)$. Then
$\lVert Q^* - Q^{\pi_k} \rVert \le \gamma^{k+1}/(1 - \gamma)$: the improved policy satisfies
$V^{\pi_{k+1}} \ge T V^{\pi_k}$, so $0 \le V^* - V^{\pi_k} \le \gamma^k/(1 - \gamma)$.

Source: derived here, from the policy improvement theorem; the rate is the one used for policy
iteration in M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349, Theorem 1. -/
theorem norm_optimalQ_sub_qValue_policyIteration_le (π₀ : S → A) (k : ℕ) :
    ‖optimalQ M γ hM hγ0 hγ1 - fun p => qValue M γ
      (policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π₀)) p.1 p.2‖ ≤
        γ ^ (k + 1) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  obtain ⟨s, a⟩ := p
  rw [Pi.sub_apply, Real.norm_eq_abs, optimalQ_eq_qValue hM hγ0 hγ1]
  have hd : ∀ s', |optimalValue M γ hM hγ0 hγ1 s' -
      policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π₀) s'| ≤ γ ^ k / (1 - γ) :=
    fun s' => by
      have h := optimalValue_sub_policyIteration_le hM hγ0 hγ1 hr01 π₀ k s'
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
  calc |qValue M γ (optimalValue M γ hM hγ0 hγ1) s a - qValue M γ
        (policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π₀)) s a|
      ≤ γ * (γ ^ k / (1 - γ)) := abs_qValue_sub_le hM hγ0 hd s a
    _ = γ ^ (k + 1) / (1 - γ) := by ring

end Iterates

/-- **For 0 < γ < 1 and ε > 0, every k ≥ ⌈log(2/(ε(1 − γ)))/log(1/γ)⌉ has 2γ^k ≤ ε(1 − γ).** This is
the number of iterations after which $\gamma^k/(1 - \gamma) \le \varepsilon/2$.

Source: derived here. -/
theorem two_mul_pow_le_of_le_ceil {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) {k : ℕ}
    (hk : ⌈Real.log (2 / (ε * (1 - γ))) / Real.log (1 / γ)⌉₊ ≤ k) :
    2 * γ ^ k ≤ ε * (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hl : 0 < Real.log (1 / γ) := Real.log_pos (by rw [lt_div_iff₀ hγ0]; linarith)
  have hk' : Real.log (2 / (ε * (1 - γ))) ≤ k * Real.log (1 / γ) := by
    rw [← div_le_iff₀ hl]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hpow : γ ^ k = Real.exp (-(k * Real.log (1 / γ))) := by
    rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [hpow]
  calc 2 * Real.exp (-(k * Real.log (1 / γ)))
      ≤ 2 * Real.exp (-Real.log (2 / (ε * (1 - γ)))) := by gcongr
    _ = ε * (1 - γ) := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

variable [DecidableEq S] {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **For a stochastic MDP with rewards in [0, 1], 0 ≤ γ < 1, 0 < ε < 1 and 0 < δ, with 64
log(3|S||A|/δ) ≤ n ε²(1 − γ)³ samples per pair and 2γ^k ≤ ε(1 − γ), with probability at least 1 − δ
the k-th Q-value iterate from any Q₀ with entries in [0, 1/(1 − γ)] and the action values of the
policy after k − 1 steps of policy iteration from any policy, both in the empirical model, are
within ε of the optimal action values of the true model.** Let the samples be independent, $n$ at
each pair with the law of its transition row, and let $\hat M$ be the empirical model. Then with
probability at least $1 - \delta$, $k$ steps of Q-value iteration in $\hat M$ from any $Q_0$ with
entries in $[0, 1/(1 - \gamma)]$, and the policy after $k - 1$ improvement steps of policy iteration
in $\hat M$ from any $\pi_0$, whose action values are the $k$-th action-value iterate when those of
$\pi_0$ count as the first, give action values within $\varepsilon$ of $Q^*$: the empirical optimal
values are within $\varepsilon/2$ of $Q^*$ (the bound on the empirical optimal values at
$\varepsilon/2$), and the iterates within $\varepsilon/2$ of the empirical optimal values. The
hypothesis on $k$ forces $k \ge 1$. In total $nN$ samples, with $N = |S||A|$, $n \ge 64 \beta^3
\log(3N/\delta)/\varepsilon^2$ and $\beta = 1/(1 - \gamma)$.

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
Theorem 1. -/
theorem measureReal_iterates_empiricalMDP_sub_le (M : MDP S A ℝ) (hM : M.Stochastic)
    (X : S → A → Fin n → Ω → S) (hX : ∀ s a i, Measurable (X s a i))
    (hI : ∀ s a, ProbabilityTheory.iIndepFun (X s a) μ)
    (hp : ∀ s a i y, μ.real (X s a i ⁻¹' {y}) = M.prob s a y) (hn : 0 < n) {γ δ L ε : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (hδ : 0 < δ) (hL : L = Real.log (3 * Fintype.card S * Fintype.card A / δ)) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hnε : 64 * L ≤ n * ε ^ 2 * (1 - γ) ^ 3) {k : ℕ}
    (hk : 2 * γ ^ k ≤ ε * (1 - γ)) {Q₀ : S × A → ℝ}
    (hQ₀ : ∀ p, Q₀ p ∈ Set.Icc 0 (1 / (1 - γ))) (π₀ : S → A) :
    1 - δ ≤ μ.real {ω |
      ‖(qBellman (Simplex.empiricalMDP M fun s a i => X s a i ω) γ)^[k] Q₀ -
          optimalQ M γ hM hγ0 hγ1‖ ≤ ε ∧
      ‖(fun p => qValue (Simplex.empiricalMDP M fun s a i => X s a i ω) γ
          (policyValue (Simplex.empiricalMDP M fun s a i => X s a i ω) γ
            (Simplex.empiricalMDP_stochastic M (fun s a i => X s a i ω) hn) hγ0 hγ1
            (policyIteration (Simplex.empiricalMDP_stochastic M (fun s a i => X s a i ω) hn)
              hγ0 hγ1 (k - 1) π₀)) p.1 p.2) - optimalQ M γ hM hγ0 hγ1‖ ≤ ε} := by
  have h1γ : 0 < 1 - γ := by linarith
  have hmain := (Simplex.measureReal_norm_optimalQ_empiricalMDP_sub_le M hM X hX hI hp hn hγ0 hγ1
    hr01 hδ hL).2 (ε / 2) (by positivity)
    (by
      have : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ε])
    (by nlinarith)
  refine hmain.trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set M' := Simplex.empiricalMDP M fun s a i => X s a i ω
  have hM' : M'.Stochastic := Simplex.empiricalMDP_stochastic M _ hn
  have hr' : ∀ s a, 0 ≤ M'.reward s a ∧ M'.reward s a ≤ 1 := hr01
  have hgk : γ ^ k / (1 - γ) ≤ ε / 2 := by
    rw [div_le_iff₀ h1γ]
    linarith
  -- `k ≥ 1`, as `2 γ^k ≤ ε (1 - γ) < 1`
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    nlinarith
  have hgk1 : γ ^ (k - 1 + 1) / (1 - γ) ≤ ε / 2 := by rwa [Nat.sub_add_cancel hk1]
  constructor
  · have h1 := norm_qBellman_iterate_sub_optimalQ_le hM' hγ0 hγ1 hr' hQ₀ k
    refine (norm_sub_le_norm_sub_add_norm_sub _ (optimalQ M' γ hM' hγ0 hγ1) _).trans ?_
    linarith [h1.trans hgk]
  · have h2 := norm_optimalQ_sub_qValue_policyIteration_le hM' hγ0 hγ1 hr' π₀ (k - 1)
    rw [norm_sub_rev] at h2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (optimalQ M' γ hM' hγ0 hγ1) _).trans ?_
    linarith [h2.trans hgk1]

end CSLibExt.Algorithms.Lean.MDP.GenerativeModelIterates
