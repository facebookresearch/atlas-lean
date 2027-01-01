/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SoftmaxPolicyGradient
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Near-stationary points of the log-barrier regularized softmax objective

For a finite stochastic Markov decision process with discount `0 ≤ γ < 1`, weights `μ` on the
states and softmax policies `π_θ` (`StochasticPolicy.softmax`), the log-barrier regularized
objective is `L_λ(θ) = V^{π_θ}(μ) + λ / (|S| |A|) ∑ s, ∑ a, log π_θ(a | s)`
(`logBarrierObjective`). The barrier keeps every action probability away from zero, and its
partial derivative in the coordinate `θ(s, a)` is `λ / (|S| |A|) (1 - |A| π_θ(a | s))`.

## Main statements

* `logBarrierObjective_near_stationary`: if every partial derivative of `L_λ` at `θ` is at most
  `λ / (|S| |A|)`, then `d_μ(s) A^{π_θ}(s, a) ≤ (1 - γ) λ / |S|` for all `s` and `a`, where
  `d_μ` is the `μ`-weighted discounted occupancy of `π_θ`. With nonnegative weights and a bound
  `C` on the distribution mismatch between an optimal deterministic policy's occupancy under `ρ`
  and `μ`, the suboptimality of `π_θ` under `ρ` is at most `C λ / (1 - γ)`.

## Implementation notes

The partial derivative of the value term is main's `hasDerivAt_softmaxObjective`. The bound on
the suboptimality combines the performance difference lemma against the optimal policy
(`performance_difference_initial`) with the lower bound `1 - γ` on the occupancy of the start
state (`one_sub_le_visitation_self`).

## References

* A. Agarwal, S. M. Kakade, J. D. Lee, G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, JMLR 22(98), 2021, arXiv:1908.00261 (not
  read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Real StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ}

/-- **The log-barrier regularized softmax objective.** For a Markov decision process with finite
sets of states $S$ and actions $A$ (at least one action), a discount $0 \le \gamma < 1$, real
weights $\mu$ on the states, a real number $\lambda$ and logits $\theta : S \times A \to \mathbb R$,
it is
$L_\lambda(\theta) = \sum_{s_0} \mu(s_0)\, V^{\pi_\theta}(s_0)
+ \frac{\lambda}{\lvert S \rvert \lvert A \rvert} \sum_{s \in S} \sum_{a \in A}
\log \pi_\theta(a \mid s)$,
where $\pi_\theta(a \mid s) = e^{\theta(s, a)} / \sum_b e^{\theta(s, b)}$ is the softmax policy
of $\theta$ and $V^{\pi_\theta}$ is its value.

Source: introduced here. -/
noncomputable def logBarrierObjective (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → ℝ) (lam : ℝ) (θ : S → A → ℝ) : ℝ :=
  softmaxObjective hM hγ0 hγ1 μ θ +
    lam / (Fintype.card S * Fintype.card A) * ∑ s, ∑ a, log ((softmax θ).prob s a)

-- Along the coordinate `a` of a row `v`, the log-partition function has derivative
-- `e^{v a} / ∑ b, e^{v b}`.
private theorem hasDerivAt_log_sum_exp_update (v : A → ℝ) (a : A) :
    HasDerivAt (fun x => log (∑ b, exp (Function.update v a x b)))
      (exp (v a) / ∑ b, exp (v b)) (v a) := by
  classical
  have hpart : HasDerivAt (fun x => ∑ b, exp (Function.update v a x b)) (exp (v a)) (v a) := by
    have h := HasDerivAt.fun_sum (u := univ) (x := v a)
      (A := fun b x => exp (Function.update v a x b))
      (A' := fun b => if b = a then exp (v a) else 0) fun b _ => by
        by_cases hb : b = a
        · subst hb
          simpa only [Function.update_self, ↓reduceIte] using hasDerivAt_exp (v b)
        · simpa only [Function.update_of_ne hb, hb, ↓reduceIte] using
            hasDerivAt_const (v a) (exp (v b))
    simpa only [Finset.sum_ite_eq', mem_univ, ↓reduceIte] using h
  have hpos : 0 < ∑ b, exp (Function.update v a (v a) b) := by
    rw [Function.update_eq_self]
    exact Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have h := hpart.log hpos.ne'
  rwa [Function.update_eq_self] at h

-- Along the coordinate `θ(s, a)`, the barrier `∑ s', ∑ a', log π_θ(a' | s')` has derivative
-- `1 - |A| π_θ(a | s)`.
private theorem hasDerivAt_sum_log_softmax (θ : S → A → ℝ) (s : S) (a : A) :
    HasDerivAt (fun x => ∑ s', ∑ a',
        log ((softmax (Function.update θ s (Function.update (θ s) a x))).prob s' a'))
      (1 - Fintype.card A * (softmax θ).prob s a) (θ s a) := by
  classical
  set v := θ s with hv
  -- the row of state `s`: its sum has derivative `1`, and its log-partition function the
  -- probability of `a`
  have hrow : HasDerivAt (fun x => ∑ a', Function.update v a x a') 1 (v a) := by
    have h := HasDerivAt.fun_sum (u := univ) (x := v a) (A := fun a' x => Function.update v a x a')
      (A' := fun a' => if a' = a then 1 else 0) fun a' _ => by
        by_cases ha : a' = a
        · subst ha
          simpa only [Function.update_self, ↓reduceIte] using hasDerivAt_id' (v a')
        · simpa only [Function.update_of_ne ha, ha, ↓reduceIte] using hasDerivAt_const (v a) (v a')
    simpa only [Finset.sum_ite_eq', mem_univ, ↓reduceIte] using h
  have hlog := hasDerivAt_log_sum_exp_update v a
  have hstate : HasDerivAt (fun x => ∑ a', (Function.update v a x a' -
      log (∑ b, exp (Function.update v a x b))))
      (1 - Fintype.card A * (softmax θ).prob s a) (v a) := by
    have h := hrow.sub (hlog.const_mul (Fintype.card A : ℝ))
    rw [softmax_prob, ← hv]
    convert h using 1
    funext x
    rw [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- every other state contributes a constant
  have h := HasDerivAt.fun_sum (u := univ) (x := v a)
    (A := fun s' x => ∑ a', log ((softmax (Function.update θ s
      (Function.update (θ s) a x))).prob s' a'))
    (A' := fun s' => if s' = s then 1 - Fintype.card A * (softmax θ).prob s a else 0)
    fun s' _ => by
      simp only [log_softmax_prob, lse]
      by_cases hs : s' = s
      · subst hs
        simpa only [Function.update_self, ↓reduceIte, ← hv] using hstate
      · simpa only [Function.update_of_ne hs, hs, ↓reduceIte] using
          hasDerivAt_const (v a) (∑ a', (θ s' a' - log (∑ b, exp (θ s' b))))
  simpa only [Finset.sum_ite_eq', mem_univ, ↓reduceIte] using h

/-- **Near-stationary points of the log-barrier regularized softmax objective are
near-optimal.** Let $M$ be a Markov decision process with finite sets of states $S$ and actions
$A$ (at least one action), real rewards $r(s, a)$ and transition probabilities
$P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. For
a stochastic policy $\nu$, let $V^\nu$ be its value,
$Q^\nu(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\nu(s')$ its action value,
$A^\nu(s, a) = Q^\nu(s, a) - V^\nu(s)$ its advantage, and
$d^\nu_{s_0}(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr^\nu(s_t = s \mid s_0)$ its discounted
occupancy from the state $s_0$. For logits $\theta : S \times A \to \mathbb R$, let
$\pi_\theta(a \mid s) = e^{\theta(s, a)} / \sum_b e^{\theta(s, b)}$. Let $\mu$ be nonnegative
weights on the states, let $\lambda \ge 0$, and let
$L_\lambda(\theta) = \sum_{s_0} \mu(s_0)\, V^{\pi_\theta}(s_0)
+ \frac{\lambda}{\lvert S \rvert \lvert A \rvert} \sum_{s, a} \log \pi_\theta(a \mid s)$.
Fix logits $\theta$, write $\pi = \pi_\theta$ and $d_\mu(s) = \sum_{s_0} \mu(s_0)\, d^\pi_{s_0}(s)$,
and suppose that for every state $s$ and action $a$, the function that sends a real $x$ to
$L_\lambda$ at $\theta$ with the entry $\theta(s, a)$ replaced by $x$ has, at $x = \theta(s, a)$,
a derivative at most $\lambda / (\lvert S \rvert \lvert A \rvert)$. Then:

1. $d_\mu(s)\, A^\pi(s, a) \le (1 - \gamma) \lambda / \lvert S \rvert$ for every state $s$ and
   action $a$;
2. for nonnegative weights $\rho$ on the states, a deterministic policy $\sigma$ whose value is
   the optimal value $V^*$, and a real $C \ge 0$ such that
   $\sum_{s_0} \rho(s_0)\, d^\sigma_{s_0}(s) \le C \mu(s)$ for every state $s$,
   $\sum_{s_0} \rho(s_0) \bigl(V^*(s_0) - V^\pi(s_0)\bigr) \le C \lambda / (1 - \gamma)$.

Source: derived here. Background: A. Agarwal, S. M. Kakade, J. D. Lee, G. Mahajan, *On the
Theory of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, JMLR
22(98), 2021, arXiv:1908.00261 (not read; unverified). -/
theorem logBarrierObjective_near_stationary (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {lam : ℝ} (hlam : 0 ≤ lam) (θ : S → A → ℝ)
    {D : S → A → ℝ}
    (hD : ∀ s a, HasDerivAt (fun x => logBarrierObjective hM hγ0 hγ1 μ lam
      (Function.update θ s (Function.update (θ s) a x))) (D s a) (θ s a))
    (hDle : ∀ s a, D s a ≤ lam / (Fintype.card S * Fintype.card A)) :
    (∀ s a, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s) *
        advantage hM hγ0 hγ1 (softmax θ) s a ≤ (1 - γ) * lam / Fintype.card S) ∧
    ∀ (ρ : S → ℝ), (∀ s, 0 ≤ ρ s) → ∀ σ : S → A,
      policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1 → ∀ {C : ℝ}, 0 ≤ C →
      (∀ s, ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 (ofDet σ) s₀ s ≤ C * μ s) →
      ∑ s₀, ρ s₀ * (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 (softmax θ) s₀) ≤
        C * lam / (1 - γ) := by
  set pol := softmax θ
  have h1γ : 0 < 1 - γ := by linarith
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set dμ : S → ℝ := fun s => ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 pol s₀ s
  -- item 1, from the closed form of the partial derivative
  have item1 : ∀ s a, dμ s * advantage hM hγ0 hγ1 pol s a ≤ (1 - γ) * lam / Fintype.card S := by
    intro s a
    have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s⟩
    have hreg : HasDerivAt (fun x => logBarrierObjective hM hγ0 hγ1 μ lam
        (Function.update θ s (Function.update (θ s) a x)))
        (softmaxPolicyGradient hM hγ0 hγ1 μ θ s a + lam / (Fintype.card S * Fintype.card A) *
          (1 - Fintype.card A * pol.prob s a)) (θ s a) :=
      (hasDerivAt_softmaxObjective hM hγ0 hγ1 μ θ s a).add
        ((hasDerivAt_sum_log_softmax θ s a).const_mul _)
    have hle := hDle s a
    rw [(hD s a).unique hreg] at hle
    have hp : 0 < pol.prob s a := softmax_prob_pos θ s a
    have hg : (1 - γ)⁻¹ * dμ s * pol.prob s a * advantage hM hγ0 hγ1 pol s a ≤
        lam * pol.prob s a / Fintype.card S := by
      have e : lam / (Fintype.card S * Fintype.card A) * (1 - Fintype.card A * pol.prob s a) =
          lam / (Fintype.card S * Fintype.card A) - lam * pol.prob s a / Fintype.card S := by
        field_simp
      simp only [softmaxPolicyGradient] at hle
      linarith
    have h2 : dμ s * advantage hM hγ0 hγ1 pol s a * pol.prob s a ≤
        (1 - γ) * lam / Fintype.card S * pol.prob s a := by
      calc dμ s * advantage hM hγ0 hγ1 pol s a * pol.prob s a
          = (1 - γ) * ((1 - γ)⁻¹ * dμ s * pol.prob s a * advantage hM hγ0 hγ1 pol s a) := by
            field_simp
        _ ≤ (1 - γ) * (lam * pol.prob s a / Fintype.card S) :=
            mul_le_mul_of_nonneg_left hg h1γ.le
        _ = (1 - γ) * lam / Fintype.card S * pol.prob s a := by ring
    exact le_of_mul_le_mul_right h2 hp
  refine ⟨item1, fun ρ hρ σ hσ C hC0 hC => ?_⟩
  -- item 2: the performance difference lemma against `σ`
  set dσ : S → ℝ := fun s => ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 (ofDet σ) s₀ s
  have hpd := performance_difference_initial hM hγ0 hγ1 pol (ofDet σ) ρ
  rw [stochValue_ofDet, hσ] at hpd
  have hσsum : ∀ s, ∑ a, (ofDet σ).prob s a * advantage hM hγ0 hγ1 pol s a =
      advantage hM hγ0 hγ1 pol s (σ s) := fun s => by
    simp only [ofDet_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  simp only [hσsum] at hpd
  have hlhs : ∑ s₀, ρ s₀ * (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 pol s₀) =
      (1 - γ)⁻¹ * ∑ s, dσ s * advantage hM hγ0 hγ1 pol s (σ s) := by
    rw [← hpd, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs]
  -- each state contributes at most `C λ / |S|`
  have hterm : ∀ s, dσ s * advantage hM hγ0 hγ1 pol s (σ s) ≤ C * lam / Fintype.card S := by
    intro s
    have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s⟩
    have hdσ : 0 ≤ dσ s := Finset.sum_nonneg fun s₀ _ =>
      mul_nonneg (hρ s₀) (occupancy_nonneg hM hγ0 hγ1 _ s₀ s)
    set adv := advantage hM hγ0 hγ1 pol s (σ s)
    rcases le_or_gt adv 0 with hadv | hadv
    · calc dσ s * adv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdσ hadv
        _ ≤ C * lam / Fintype.card S := by positivity
    · -- `μ(s) ≤ d_μ(s) / (1 - γ)`: the occupancy of the start state is at least `1 - γ`
      have hself : 1 - γ ≤ occupancy hM hγ0 hγ1 pol s s :=
        one_sub_le_visitation_self (policyKernel_mem hM pol) hγ0 hγ1 s
      have hμd : (1 - γ) * μ s ≤ dμ s :=
        calc (1 - γ) * μ s ≤ μ s * occupancy hM hγ0 hγ1 pol s s := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hself (hμ s)
          _ ≤ dμ s := Finset.single_le_sum (f := fun s₀ => μ s₀ * occupancy hM hγ0 hγ1 pol s₀ s)
              (fun s₀ _ => mul_nonneg (hμ s₀) (occupancy_nonneg hM hγ0 hγ1 _ s₀ s)) (mem_univ s)
      have hi := item1 s (σ s)
      calc dσ s * adv ≤ C * μ s * adv := mul_le_mul_of_nonneg_right (hC s) hadv.le
        _ = C / (1 - γ) * ((1 - γ) * μ s * adv) := by field_simp
        _ ≤ C / (1 - γ) * (dμ s * adv) := by
            gcongr
        _ ≤ C / (1 - γ) * ((1 - γ) * lam / Fintype.card S) := by gcongr
        _ = C * lam / Fintype.card S := by field_simp
  have hsum : ∑ s, dσ s * advantage hM hγ0 hγ1 pol s (σ s) ≤ C * lam := by
    refine (Finset.sum_le_sum fun s _ => hterm s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases eq_or_ne (Fintype.card S : ℝ) 0 with h0 | h0
    · rw [h0, zero_mul]; positivity
    · rw [mul_div_cancel₀ _ h0]
  calc (1 - γ)⁻¹ * ∑ s, dσ s * advantage hM hγ0 hγ1 pol s (σ s) ≤ (1 - γ)⁻¹ * (C * lam) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 h1γ.le)
    _ = C * lam / (1 - γ) := by rw [inv_mul_eq_div]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
