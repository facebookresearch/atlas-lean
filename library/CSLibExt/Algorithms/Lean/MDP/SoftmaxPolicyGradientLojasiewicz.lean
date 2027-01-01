/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SoftmaxPolicyGradient
public import Mathlib.Algebra.Order.Chebyshev

/-!
# A non-uniform Łojasiewicz inequality for softmax policy gradient

For a finite stochastic MDP with discount `0 ≤ γ < 1`, softmax logits `θ` with policy
`π = softmax θ` and an optimal deterministic policy `σ`, the suboptimality of `π` under
nonnegative weights `ρ` is bounded by the softmax policy gradient `g = softmaxPolicyGradient`
for weights `μ`:

`c ∑ s₀, ρ s₀ (V* s₀ - V^π s₀) ≤ C ∑ s, |g(s, σ s)| ≤ C √|S| ‖g‖₂`,

whenever `d*(s) ≤ C d^π_μ(s)` for the occupancies `d* = d^σ_ρ` and `d^π_μ`, and
`c ≤ π(σ s | s)`, in every state `s`.

## Implementation notes

The performance difference lemma (`performance_difference_initial`) with the new policy `σ`
writes the suboptimality as `(1 - γ)⁻¹ ∑ s, d*(s) A^π(s, σ s)`. Each term is at most
`(1 - γ)⁻¹ π(σ s | s) C d^π_μ(s) |A^π(s, σ s)| ≤ C |g(s, σ s)|`, and the Cauchy–Schwarz
inequality over the states (`sq_sum_le_card_mul_sum_sq`) gives the last bound. For `c < 0` the
first bound is trivial, since `V^π ≤ V*`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  {M : MDP S A ℝ} {γ : ℝ}

/-- **Non-uniform Łojasiewicz inequality for softmax policy gradient.** Let $M$ be a Markov
decision process with finite sets of states $S$ and actions $A \ne \emptyset$, real rewards and
transition probabilities that are nonnegative and sum to $1$, and let $0 \le \gamma < 1$. For a
stochastic policy $\nu$, let $V^\nu$ be its value, $A^\nu(s, a)$ its advantage and
$d^\nu_{s_0}(s)$ its discounted state occupancy from $s_0$, and let $V^*$ be the optimal value.
Let $\theta$ be logits, $\pi(a \mid s) = e^{\theta(s, a)} / \sum_b e^{\theta(s, b)}$ the softmax
policy, $\mu$ real weights, and
$$g(s, a) = \frac{1}{1 - \gamma}\, d^\pi_\mu(s)\, \pi(a \mid s)\, A^\pi(s, a), \qquad
d^\pi_\mu(s) = \sum_{s_0} \mu(s_0)\, d^\pi_{s_0}(s),$$
the softmax policy gradient. Let $\sigma$ be a deterministic policy whose value is $V^*$, let
$\rho \ge 0$ be weights, and let $d^*(s) = \sum_{s_0} \rho(s_0)\, d^\sigma_{s_0}(s)$. Let $C \ge 0$
and $c$ be real numbers with $d^*(s) \le C\, d^\pi_\mu(s)$ and $c \le \pi(\sigma(s) \mid s)$ for
every state $s$. Then

1. $c \sum_{s_0} \rho(s_0) \bigl(V^*(s_0) - V^\pi(s_0)\bigr) \le C \sum_s \lvert g(s, \sigma(s))
   \rvert$;
2. $C \sum_s \lvert g(s, \sigma(s)) \rvert \le C \sqrt{\lvert S \rvert}\,
   \bigl(\sum_{s, a} g(s, a)^2\bigr)^{1/2}$.

Source: derived here. Background: J. Mei, C. Xiao, C. Szepesvári and D. Schuurmans, *On the
Global Convergence Rates of Softmax Policy Gradient Methods*, Proceedings of the 37th
International Conference on Machine Learning (ICML), 2020 (not read; unverified). -/
theorem softmax_suboptimality_le_policyGradient (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ ρ : S → ℝ) (hρ : ∀ s, 0 ≤ ρ s) (θ : S → A → ℝ) (σ : S → A)
    (hσ : policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1) {C c : ℝ} (hC : 0 ≤ C)
    (hd : ∀ s, ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 (ofDet σ) s₀ s ≤
      C * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s)
    (hc : ∀ s, c ≤ (softmax θ).prob s (σ s)) :
    c * ∑ s₀, ρ s₀ *
        (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 (softmax θ) s₀) ≤
        C * ∑ s, |softmaxPolicyGradient hM hγ0 hγ1 μ θ s (σ s)| ∧
      C * ∑ s, |softmaxPolicyGradient hM hγ0 hγ1 μ θ s (σ s)| ≤
        C * √(Fintype.card S) * √(∑ s, ∑ a, softmaxPolicyGradient hM hγ0 hγ1 μ θ s a ^ 2) := by
  classical
  set π := softmax θ with hπ
  set g := softmaxPolicyGradient hM hγ0 hγ1 μ θ with hg
  have hk : 0 < (1 - γ)⁻¹ := inv_pos.2 (sub_pos.2 hγ1)
  have hRnn : 0 ≤ C * ∑ s, |g s (σ s)| :=
    mul_nonneg hC (Finset.sum_nonneg fun s _ => abs_nonneg _)
  refine ⟨?_, ?_⟩
  · -- The suboptimality as an average of advantages, by the performance difference lemma.
    have hpd := performance_difference_initial hM hγ0 hγ1 π (ofDet σ) ρ
    rw [stochValue_ofDet, hσ] at hpd
    have hdet : ∀ s, ∑ a, (ofDet σ).prob s a * advantage hM hγ0 hγ1 π s a =
        advantage hM hγ0 hγ1 π s (σ s) := fun s => by
      simp [ofDet_prob]
    simp only [hdet] at hpd
    have hsub : ∑ s₀, ρ s₀ * (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 π s₀) =
        (1 - γ)⁻¹ * ∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 (ofDet σ) s₀ s) *
          advantage hM hγ0 hγ1 π s (σ s) := by
      rw [← hpd, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s₀ _ => by ring
    rcases lt_or_ge c 0 with hc0 | hc0
    · -- For `c < 0` the left side is at most `0`, as `V^π ≤ V*`.
      have hnn : 0 ≤ ∑ s₀, ρ s₀ *
          (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 π s₀) :=
        Finset.sum_nonneg fun s₀ _ => mul_nonneg (hρ s₀)
          (sub_nonneg.2 (stochValue_le_optimalValue hM hγ0 hγ1 π s₀))
      exact (mul_nonpos_of_nonpos_of_nonneg hc0.le hnn).trans hRnn
    rw [hsub, ← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    set dstar := ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 (ofDet σ) s₀ s
    set dmu := ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 π s₀ s
    set adv := advantage hM hγ0 hγ1 π s (σ s)
    set p := π.prob s (σ s)
    have hdstar : 0 ≤ dstar := Finset.sum_nonneg fun s₀ _ =>
      mul_nonneg (hρ s₀) (occupancy_nonneg hM hγ0 hγ1 _ s₀ s)
    have hp : 0 ≤ p := π.prob_nonneg s (σ s)
    have hgs : g s (σ s) = (1 - γ)⁻¹ * dmu * p * adv := rfl
    rw [hgs, abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg hp]
    calc (1 - γ)⁻¹ * (c * (dstar * adv))
        ≤ (1 - γ)⁻¹ * (c * (dstar * |adv|)) := by
          gcongr
          exact le_abs_self adv
      _ ≤ (1 - γ)⁻¹ * (p * (dstar * |adv|)) := by
          gcongr
          exact hc s
      _ ≤ (1 - γ)⁻¹ * (p * (C * dmu * |adv|)) := by
          gcongr
          exact hd s
      _ ≤ (1 - γ)⁻¹ * (p * (C * |dmu| * |adv|)) := by
          gcongr
          exact le_abs_self dmu
      _ = C * ((1 - γ)⁻¹ * |dmu| * p * |adv|) := by ring
  · -- Cauchy–Schwarz over the states.
    have hsq : (∑ s, |g s (σ s)|) ^ 2 ≤ Fintype.card S * ∑ s, ∑ a, g s a ^ 2 := by
      calc (∑ s, |g s (σ s)|) ^ 2 ≤ Fintype.card S * ∑ s, |g s (σ s)| ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ Fintype.card S * ∑ s, ∑ a, g s a ^ 2 := by
            gcongr with s
            rw [sq_abs]
            exact Finset.single_le_sum (f := fun a => g s a ^ 2) (fun a _ => sq_nonneg _)
              (Finset.mem_univ (σ s))
    have hle : ∑ s, |g s (σ s)| ≤ √(Fintype.card S) * √(∑ s, ∑ a, g s a ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      calc ∑ s, |g s (σ s)| = abs (∑ s, |g s (σ s)|) :=
            (abs_of_nonneg (Finset.sum_nonneg fun s _ => abs_nonneg _)).symm
        _ ≤ _ := Real.abs_le_sqrt hsq
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle hC

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
