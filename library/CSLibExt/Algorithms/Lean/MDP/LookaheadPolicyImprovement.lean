/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration

/-!
# Policy improvement by `h`-step lookahead

Policy iteration (`PolicyIteration.lean`) improves a deterministic policy `π` by acting greedily
on its value `V^π`. Acting greedily on `T^(h - 1) V^π` instead, the result of `h - 1` steps of
value iteration from `V^π`, looks `h` steps ahead. Over the setting of `ValueIteration.lean`
(finite states and actions, stochastic transitions, real rewards, `0 ≤ γ < 1`), a policy `πh`
greedy for `T^(h - 1) V^π` (`policyBellman M γ πh W = bellman M γ W` for that `W`) satisfies
(`policyValue_lookahead`):

* `V^π ≤ T^(h - 1) V^π ≤ T^h V^π ≤ V^πh` in every state: it improves on `π` by at least `h`
  steps of value iteration;
* `V*(s) - V^πh(s) ≤ γ ^ h * ‖V* - V^π‖∞` in every state.

For `h = 1` the first item is the policy improvement theorem
(`policyValue_le_policyValue_improve`) and the second the case `k = 1`, `δ = 0` of
`optimalValue_sub_policyValue_approxPI_le`.

## Implementation notes

The values `T^j V^π` increase with `j`, from `V^π = T_π V^π ≤ T V^π` and the monotonicity of the
Bellman operator. With `W = T^(h - 1) V^π`, the inequality `W ≤ T W = T_πh W` gives `W ≤ V^πh`
(`le_policyValue_of_le_policyBellman`), hence `T^h V^π = T_πh W ≤ T_πh V^πh = V^πh`. The second
item compares `V^πh` with `T^h V^π` and `V* = T^h V*`, and uses `h` times the `γ`-contraction of the
Bellman operator (`abs_bellman_sub_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

/-- **Policy improvement by $h$-step lookahead.** Let $M$ be a Markov decision process with a
finite set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and
transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V(s')\bigr)$, let $T_\sigma$
be the Bellman operator of a deterministic policy $\sigma : S \to A$, with
$(T_\sigma V)(s) = r(s, \sigma(s)) + \gamma \sum_{s'} P(s' \mid s, \sigma(s))\, V(s')$, and let
$V^\sigma$ be the value of $\sigma$ and $V^*$ the optimal value. Let $\pi$ be a deterministic
policy, let $h \ge 1$, and let $\pi_h$ be a deterministic policy greedy for $W = T^{h-1} V^\pi$,
that is, $T_{\pi_h} W = T W$. Then:

1. $V^\pi(s) \le (T^{h-1} V^\pi)(s) \le (T^h V^\pi)(s) \le V^{\pi_h}(s)$ for every state $s$;
2. $V^*(s) - V^{\pi_h}(s) \le \gamma^h \lVert V^* - V^\pi \rVert_\infty$ for every state $s$,
   where $\lVert \cdot \rVert_\infty$ is the sup norm.

For $h = 1$, $\pi_h$ is a policy greedy for $V^\pi$, as in policy iteration.

Source: derived here. -/
theorem policyValue_lookahead (π πh : S → A) {h : ℕ} (hh : 1 ≤ h)
    (hπh : policyBellman M γ πh (valueIteration M γ (h - 1) (policyValue M γ hM hγ0 hγ1 π)) =
      bellman M γ (valueIteration M γ (h - 1) (policyValue M γ hM hγ0 hγ1 π))) :
    (policyValue M γ hM hγ0 hγ1 π ≤ valueIteration M γ (h - 1) (policyValue M γ hM hγ0 hγ1 π) ∧
      valueIteration M γ (h - 1) (policyValue M γ hM hγ0 hγ1 π) ≤
        valueIteration M γ h (policyValue M γ hM hγ0 hγ1 π) ∧
      valueIteration M γ h (policyValue M γ hM hγ0 hγ1 π) ≤ policyValue M γ hM hγ0 hγ1 πh) ∧
    ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 πh s ≤
      γ ^ h * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, (Nat.sub_add_cancel hh).symm⟩
  simp only [Nat.add_sub_cancel] at hπh ⊢
  set Vπ := policyValue M γ hM hγ0 hγ1 π
  set Vs := optimalValue M γ hM hγ0 hγ1
  set W := valueIteration M γ n Vπ
  -- the value iterates from `V^π` increase
  have hmono : Monotone fun j => valueIteration M γ j Vπ := by
    refine monotone_nat_of_le_succ fun j => ?_
    induction j with
    | zero =>
        change Vπ ≤ bellman M γ Vπ
        calc Vπ = policyBellman M γ π Vπ := (policyBellman_policyValue hM hγ0 hγ1 π).symm
          _ ≤ bellman M γ Vπ := policyBellman_le_bellman π Vπ
    | succ j ih =>
        simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
        exact bellman_mono hM hγ0 ih
  have hsucc : valueIteration M γ (n + 1) Vπ = bellman M γ W := by
    simp only [W, valueIteration, Function.iterate_succ_apply']
  have hWle : W ≤ policyValue M γ hM hγ0 hγ1 πh := by
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 πh ?_
    rw [hπh, ← hsucc]
    exact hmono (Nat.le_succ n)
  have hTh : valueIteration M γ (n + 1) Vπ ≤ policyValue M γ hM hγ0 hγ1 πh := by
    rw [hsucc, ← hπh, ← policyBellman_policyValue hM hγ0 hγ1 πh]
    exact policyBellman_mono hM hγ0 πh hWle
  refine ⟨⟨hmono (Nat.zero_le n), hmono (Nat.le_succ n), hTh⟩, fun s => ?_⟩
  -- `h` applications of the `γ`-contraction of `T`
  have hcontr : ∀ j s, |valueIteration M γ j Vs s - valueIteration M γ j Vπ s| ≤
      γ ^ j * dist Vs Vπ := by
    intro j
    induction j with
    | zero =>
        intro s
        rw [pow_zero, one_mul, ← Real.dist_eq]
        exact dist_le_pi_dist Vs Vπ s
    | succ j ih =>
        intro s
        simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
        calc |bellman M γ ((bellman M γ)^[j] Vs) s - bellman M γ ((bellman M γ)^[j] Vπ) s|
            ≤ γ * (γ ^ j * dist Vs Vπ) := abs_bellman_sub_le hM hγ0 ih s
          _ = γ ^ (j + 1) * dist Vs Vπ := by ring
  have hfix : valueIteration M γ (n + 1) Vs = Vs :=
    Function.iterate_fixed (bellman_optimalValue hM hγ0 hγ1) (n + 1)
  have h1 := (abs_le.1 (hcontr (n + 1) s)).2
  rw [hfix] at h1
  linarith [hTh s]

end Cslib.Algorithms.Lean.MarkovDecision
