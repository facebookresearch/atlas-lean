/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedPolicySwitches
public import CSLibExt.Algorithms.Lean.MDP.LookaheadPolicyImprovement
public import Mathlib.Analysis.Normed.Group.Real

/-!
# One step of Howard's policy iteration multiplies the sup-norm error by at most $\gamma$

Howard's policy iteration evaluates the current policy $\pi$ exactly and then switches, at every
state of positive gain, to an admissible action of maximal action value, keeping $\pi$ at every
other state. For a stochastic Markov decision process with finitely many states, a nonempty finite
set of actions, $0 \le \gamma < 1$ and nonempty admissible action sets $A(s)$, one such step from an
admissible policy multiplies the distance to the optimal admissible value $V^*$ by at most $\gamma$:
$\|V^* - V^{\pi'}\|_\infty \le \gamma \|V^* - V^\pi\|_\infty$. All policies are deterministic and
stationary. With one set of actions the same holds for every policy $\pi'$ that is greedy for
$V^\pi$; the general case reduces to it by the copied model of `DiscountedPolicySwitches`.

**Setting.** Markov decision processes, action values, the Bellman operators, policy values and the
optimal value are those of `ValueIteration`; admissible sets are the menus of `UCT`, and the gain
and Howard's rule (`IsHowardSwitch`) are those of `DiscountedPolicySwitches`. Rewards are expected
rewards $R(s, a)$: rewards $r(s, a, s')$ paid on the transitions enter through
$R(s, a) = \sum_{s'} P(s, a, s') r(s, a, s')$. The norm of a function on the states is the maximum
of its absolute values over the states, and $0$ when there are no states; then both sides of each
inequality are $0$.

* `norm_optimalValue_sub_policyValue_le`: with one set of actions, every policy greedy for $V^\pi$
  is at most $\gamma$ times as far from the optimal value as $\pi$, the case of one step in the
  bound for lookahead policies, `policyValue_lookahead`.
* `exists_isGreatest_policyValue`: the optimal admissible value exists: at every state the values of
  the admissible policies have a maximum.
* `norm_sub_policyValue_le_of_isHowardSwitch`: one step of Howard's rule from an admissible policy
  contracts the distance to the optimal admissible value by $\gamma$, by the reduction
  `withCopies_reduction` to one set of actions.

## References

* B. Scherrer, *Improved and generalized upper bounds on the complexity of policy iteration*,
  Mathematics of Operations Research (2016), in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions, all admissible, and $0 \le \gamma < 1$, a policy greedy for $V^\pi$ is at most $\gamma$
times as far from the optimal value as $\pi$.** If $T^{\pi'} V^\pi = T V^\pi$, then
$\|V^* - V^{\pi'}\|_\infty \le \gamma \|V^* - V^\pi\|_\infty$.

Source: derived here, from the bound $V^* - V^{\pi_h} \le \gamma^h \|V^* - V^\pi\|_\infty$ for a
policy $\pi_h$ greedy for $T^{h-1} V^\pi$ (policyValue_lookahead) with $h = 1$. The contraction is
in substance in B. Scherrer, *Improved and generalized upper bounds on the complexity of policy
iteration*, Mathematics of Operations Research (2016). -/
theorem norm_optimalValue_sub_policyValue_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π π' : S → A)
    (hg : policyBellman M γ π' (policyValue M γ hM hγ0 hγ1 π) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 π)) :
    ‖optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 π'‖ ≤
      γ * ‖optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 π‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).2 fun s => ?_
  have hle := policyValue_le_optimalValue hM hγ0 hγ1 π' s
  have h1 := (policyValue_lookahead hM hγ0 hγ1 π π' (h := 1) le_rfl hg).2 s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle), ← dist_eq_norm]
  rwa [pow_one] at h1

-- A Howard step in a model where every action is admissible is greedy for `V^π`.
private theorem policyBellman_eq_bellman_of_isHowardSwitch (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (Q : UCT.Menu S A) (hQ : ∀ s, Q.actions s = univ) {π π' : S → A}
    (h : IsHowardSwitch M γ hM hγ0 hγ1 Q π π') :
    policyBellman M γ π' (policyValue M γ hM hγ0 hγ1 π) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 π) := by
  set V := policyValue M γ hM hγ0 hγ1 π
  funext s
  have hsup : (Q.actions s).sup' (Q.nonempty s) (qValue M γ V s) = bellman M γ V s := by
    exact Finset.sup'_congr (Q.nonempty s) (hQ s) fun _ _ => rfl
  by_cases hg : 0 < switchGain M γ hM hγ0 hγ1 Q π s
  · exact ((h s).1 hg).2.trans hsup
  · have hπ : π' s = π s := (h s).2 (not_lt.mp hg)
    have hself : qValue M γ V s (π s) = V s := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
    have hle : qValue M γ V s (π s) ≤ (Q.actions s).sup' (Q.nonempty s) (qValue M γ V s) :=
      (policyBellman_le_bellman (M := M) (γ := γ) π V s).trans hsup.ge
    have hge : (Q.actions s).sup' (Q.nonempty s) (qValue M γ V s) ≤ qValue M γ V s (π s) := by
      have := not_lt.mp hg
      unfold switchGain at this
      linarith
    change qValue M γ V s (π' s) = _
    rw [hπ, ← hsup]
    exact le_antisymm hle hge

omit [Fintype A] in
/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions, $0 \le \gamma < 1$ and nonempty admissible action sets $A(s)$, the values of the admissible
policies have a maximum at every state.** There is a function $V^*$ on the states such that, at
every state $s$, $V^*(s)$ is the maximum of the values $V^\sigma(s)$ of the policies $\sigma$ with
$\sigma(s') \in A(s')$ at every state $s'$.

Source: derived here, from the reduction to one set of actions by copies of admissible actions
(withCopies_reduction), whose optimal value is this maximum. -/
theorem exists_isGreatest_policyValue [Finite A] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (P : UCT.Menu S A) :
    ∃ V : S → ℝ, ∀ s, IsGreatest {x | ∃ σ : S → A, (∀ s, σ s ∈ P.actions s) ∧
      policyValue M γ hM hγ0 hγ1 σ s = x} (V s) := by
  classical
  have := Fintype.ofFinite A
  let Q : UCT.Menu S A := ⟨fun _ => univ, fun _ => univ_nonempty⟩
  exact ⟨_, (withCopies_reduction hM hγ0 hγ1 P Q (fun _ => rfl)
    (a₀ := fun s => (P.nonempty s).choose) fun s => (P.nonempty s).choose_spec).2.2.1⟩

omit [Fintype A] in
/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions, $0 \le \gamma < 1$ and nonempty admissible action sets $A(s)$, one step of Howard's policy
iteration from an admissible policy contracts the distance to the optimal admissible value by the
factor $\gamma$.** Let $V^*(s)$ be the maximum of the values of the admissible policies at every
state $s$, let $\pi(s) \in A(s)$ at every state, and let $\pi'$ follow from $\pi$ by any step of
Howard's rule. Then $\|V^* - V^{\pi'}\|_\infty \le \gamma \|V^* - V^\pi\|_\infty$.

Source: B. Scherrer, *Improved and generalized upper bounds on the complexity of policy
iteration*, Mathematics of Operations Research (2016), in substance. -/
theorem norm_sub_policyValue_le_of_isHowardSwitch [Finite A] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P : UCT.Menu S A) {V : S → ℝ}
    (hV : ∀ s, IsGreatest {x | ∃ σ : S → A, (∀ s, σ s ∈ P.actions s) ∧
      policyValue M γ hM hγ0 hγ1 σ s = x} (V s))
    {π π' : S → A} (hπ : ∀ s, π s ∈ P.actions s) (h : IsHowardSwitch M γ hM hγ0 hγ1 P π π') :
    ‖V - policyValue M γ hM hγ0 hγ1 π'‖ ≤ γ * ‖V - policyValue M γ hM hγ0 hγ1 π‖ := by
  classical
  have := Fintype.ofFinite A
  let Q : UCT.Menu S A := ⟨fun _ => univ, fun _ => univ_nonempty⟩
  set a₀ : S → A := fun s => (P.nonempty s).choose
  have ha₀ : ∀ s, a₀ s ∈ P.actions s := fun s => (P.nonempty s).choose_spec
  obtain ⟨-, hval, hopt, -, -, -, -, hkeep, -⟩ :=
    withCopies_reduction hM hγ0 hγ1 P Q (fun _ => rfl) ha₀
  have hM' := withCopies_stochastic hM P a₀
  have hπ' : ∀ s, π' s ∈ P.actions s := (policyValue_le_of_switch hM hγ0 hγ1 P hπ (Or.inl h)).1
  -- the optimal value of the copied model is `V`
  have hVeq : optimalValue (withCopies M P a₀) γ hM' hγ0 hγ1 = V :=
    funext fun s => (hopt s).unique (hV s)
  have hstep := policyBellman_eq_bellman_of_isHowardSwitch hM' hγ0 hγ1 Q (fun _ => rfl)
    ((hkeep π π' hπ).1 h)
  have key := norm_optimalValue_sub_policyValue_le hM' hγ0 hγ1 π π' hstep
  rwa [hVeq, hval π hπ, hval π' hπ'] at key

end Cslib.Algorithms.Lean.MarkovDecision
