/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration

/-!
# Optimism from exploration bonuses

Model-based exploration plans in an estimated model whose rewards carry an exploration bonus.
This file compares the optimal value of the true finite discounted Markov decision process `M`
with that of a second model `M'` on the same states and actions, such as the bonus-augmented
model with rewards `r̂ + b` and transitions `P̂` of an estimated model.

* If the action values of `M'` at the optimal value `V*` of `M` are at least those of `M`, the
  optimal value `V'` of `M'` is optimistic: `V* ≤ V'`. With `r̂ = r`, this holds when the bonus
  covers the transition error at `V*`, `b(s, a) ≥ γ |∑ y, (P̂ - P)(y | s, a) V*(y)|`.
* If moreover the action values of the two models at `V'` differ by at most `ε`, the greedy policy
  `π'` of `M'` for `V'` is near-optimal in `M`: `0 ≤ V* - V^{π'} ≤ V' - V^{π'} ≤ ε / (1 - γ)`.

## Implementation notes

For optimism, `V* = T V* ≤ T' V* = T'^σ V*` for the greedy policy `σ` of `M'` for `V*`, so
`V* ≤ V'^σ ≤ V'` by `le_policyValue_of_le_policyBellman` and `policyValue_le_optimalValue` in
`M'`. For near-optimality, `V' - V^{π'}` at `s` is the difference of the two models' action values
at `V'`, plus the difference of the action values of `M` at `V'` and at `V^{π'}`, both at
`(s, π' s)`; the first is at most `ε` and the second at most `γ d`, where
`d = max_x |V' x - V^{π'} x|` (`abs_qValue_sub_le`). So `d ≤ ε + γ d`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M M' : MDP S A ℝ} {γ : ℝ}

/-- **Optimism from exploration bonuses.** Let $M$ and $M'$ be Markov decision processes with the
same finite set of states $S$ and finite nonempty set of actions $A$, real rewards and transition
probabilities that are nonnegative and sum to $1$, and let $0 \le \gamma < 1$. Write
$q_M(V)(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a)\, V(y)$ for the action values of $M$ at a
function $V$ on the states, and similarly $q_{M'}$. Let $V^*$ and $V'$ be the optimal values of
$M$ and $M'$, let $\pi'$ be the greedy policy of $M'$ for $V'$, and let $V^{\pi'}$ be the value of
$\pi'$ in $M$. Suppose that $q_M(V^*)(s, a) \le q_{M'}(V^*)(s, a)$ for all $s$ and $a$. Then

1. $V^*(s) \le V'(s)$ for every state $s$;
2. if $\varepsilon$ is a real number with
   $\lvert q_{M'}(V')(s, a) - q_M(V')(s, a) \rvert \le \varepsilon$ for all $s$ and $a$, then for
   every state $s$,
   $0 \le V^*(s) - V^{\pi'}(s) \le V'(s) - V^{\pi'}(s) \le \varepsilon / (1 - \gamma)$.

Source: derived here. Background: M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for
Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning
(ICML), 2017 (not read; unverified); A. L. Strehl and M. L. Littman, *An analysis of model-based
Interval Estimation for Markov Decision Processes*, Journal of Computer and System Sciences 74
(2008) (not read; unverified). -/
theorem optimalValue_le_optimalValue_of_qValue_le (hM : M.Stochastic) (hM' : M'.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hq : ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
      qValue M' γ (optimalValue M γ hM hγ0 hγ1) s a) :
    optimalValue M γ hM hγ0 hγ1 ≤ optimalValue M' γ hM' hγ0 hγ1 ∧
      ∀ ε : ℝ, (∀ s a, |qValue M' γ (optimalValue M' γ hM' hγ0 hγ1) s a -
          qValue M γ (optimalValue M' γ hM' hγ0 hγ1) s a| ≤ ε) →
        ∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1
              (greedy M' γ (optimalValue M' γ hM' hγ0 hγ1)) s ∧
          optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1
              (greedy M' γ (optimalValue M' γ hM' hγ0 hγ1)) s ≤
            optimalValue M' γ hM' hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1
              (greedy M' γ (optimalValue M' γ hM' hγ0 hγ1)) s ∧
          optimalValue M' γ hM' hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1
              (greedy M' γ (optimalValue M' γ hM' hγ0 hγ1)) s ≤ ε / (1 - γ) := by
  set V := optimalValue M γ hM hγ0 hγ1 with hV
  set V' := optimalValue M' γ hM' hγ0 hγ1 with hV'
  -- Optimism: `V* = T V* ≤ T' V* = T'^σ V*` for the greedy policy `σ` of `M'` for `V*`.
  have hopt : V ≤ V' := by
    have hle : V ≤ policyBellman M' γ (greedy M' γ V) V := by
      rw [policyBellman_greedy]
      intro s
      conv_lhs => rw [hV, ← bellman_optimalValue hM hγ0 hγ1, ← hV]
      exact Finset.sup'_le _ _ fun a _ =>
        (hq s a).trans (Finset.le_sup' (qValue M' γ V s) (Finset.mem_univ a))
    exact (le_policyValue_of_le_policyBellman hM' hγ0 hγ1 _ hle).trans
      (policyValue_le_optimalValue hM' hγ0 hγ1 _)
  refine ⟨hopt, fun ε hε s => ?_⟩
  set π' := greedy M' γ V'
  set W := policyValue M γ hM hγ0 hγ1 π' with hW
  have hWV : W ≤ V := policyValue_le_optimalValue hM hγ0 hγ1 π'
  refine ⟨sub_nonneg.2 (hWV s), sub_le_sub_right (hopt s) _, ?_⟩
  -- Near-optimality: with `d = max_x |V' x - W x|`, `d ≤ ε + γ d`.
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε s (Classical.arbitrary A))
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  set D : S → ℝ := fun x => V' x - W x with hD
  set d := Finset.univ.sup' hne fun x => |D x| with hd
  have hDs : ∀ x, |D x| ≤ d := fun x => Finset.le_sup' (fun x => |D x|) (Finset.mem_univ x)
  have hstep : ∀ x, |D x| ≤ ε + γ * d := fun x => by
    have h1 : V' x = qValue M' γ V' x (π' x) := by
      conv_lhs => rw [hV', ← bellman_optimalValue hM' hγ0 hγ1, ← hV',
        ← policyBellman_greedy (M := M') (γ := γ) V']
      rfl
    have h2 : W x = qValue M γ W x (π' x) := by
      conv_lhs => rw [hW, ← policyBellman_policyValue hM hγ0 hγ1 π', ← hW]
      rfl
    have h3 := abs_qValue_sub_le (M := M) hM hγ0 (V := V') (W := W) (d := d) hDs x (π' x)
    calc |D x| = |(qValue M' γ V' x (π' x) - qValue M γ V' x (π' x)) +
          (qValue M γ V' x (π' x) - qValue M γ W x (π' x))| := by
          simp only [hD]; rw [h1, h2]; ring_nf
      _ ≤ |qValue M' γ V' x (π' x) - qValue M γ V' x (π' x)| +
          |qValue M γ V' x (π' x) - qValue M γ W x (π' x)| := abs_add_le _ _
      _ ≤ ε + γ * d := add_le_add (hε x (π' x)) h3
  have hmax : d ≤ ε + γ * d := Finset.sup'_le _ _ fun x _ => hstep x
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hbound : d ≤ ε / (1 - γ) := by
    rw [le_div_iff₀ h1γ]; linarith
  exact (le_abs_self (D s)).trans ((hDs s).trans hbound)

end Cslib.Algorithms.Lean.MarkovDecision
