/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedPolicySwitches
import CSLibExt.Algorithms.Lean.MDP.PrioritizedBackups

/-!
# One step of Simplex policy iteration and the sum of the value errors

For a discounted Markov decision process with $n \ge 1$ states, a nonempty finite set of actions,
nonempty admissible action sets, real rewards, stochastic transitions and discount
$0 \le \gamma < 1$, one step of Simplex policy iteration from an admissible deterministic stationary
policy $\pi$ switches, at one state of largest positive gain, to a maximizing admissible action. The
resulting policy $\pi'$ satisfies

$$E(\pi') \le \Big(1 - \frac{1 - \gamma}{n}\Big) E(\pi), \qquad
E(\pi) = \sum_s \big(V^*(s) - V^\pi(s)\big),$$

with $V^*$ the optimal value over admissible policies.

**Setting.** The process, the values and the Simplex rule `IsSimplexSwitch` are those of
`ValueIteration` and `DiscountedPolicySwitches`. The gain at a state is the maximum of the action
values against $V^\pi$ over the admissible actions, minus $V^\pi$ there, and the rule applies only
when some gain is positive. Rewards are expected rewards $R(s, a)$: transition rewards
$r(s, a, s')$ enter through $R(s, a) = \sum_{s'} P(s, a, s') \, r(s, a, s')$. The discount may be
$0$.

* `sum_optimalValue_sub_policyValue_le_of_isSimplexSwitch`: the bound with one action set at every
  state, for the optimal value `optimalValue`.
* `sum_sub_policyValue_le_of_isSimplexSwitch`: the bound with state-dependent admissible sets, for
  the greatest admissible value, through the reduction `withCopies_reduction`.

## References

* B. Scherrer, *Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*,
  Mathematics of Operations Research (2016), arXiv:1306.0386, Section 1 for the rule and Lemma 3
  for the rate, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-- **One step of Simplex policy iteration from a policy, with one action set, multiplies the sum of
the value errors by at most $1 - (1 - \gamma)/n$.** For a stochastic Markov decision process with
finitely many states, a finite nonempty set of actions, all of them admissible at every state, and
$0 \le \gamma < 1$, if $\pi'$ arises from $\pi$ by the Simplex rule, then

$$\sum_s \big(V^*(s) - V^{\pi'}(s)\big) \le \Big(1 - \frac{1 - \gamma}{n}\Big)
\sum_s \big(V^*(s) - V^\pi(s)\big),$$

with $V^*$ the optimal value and $n$ the number of states. Transition rewards enter through
$R(s, a) = \sum_{s'} P(s, a, s') \, r(s, a, s')$.

Source: B. Scherrer, *Improved and Generalized Upper Bounds on the Complexity of Policy
Iteration*, Mathematics of Operations Research (2016), arXiv:1306.0386, Lemma 3, in substance.
Derived here: this statement. -/
theorem sum_optimalValue_sub_policyValue_le_of_isSimplexSwitch (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Q : UCT.Menu S A) (hQ : ∀ s, Q.actions s = univ)
    {π π' : S → A} (h : IsSimplexSwitch M γ hM hγ0 hγ1 Q π π') :
    ∑ s, (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π' s) ≤
      (1 - (1 - γ) / Fintype.card S) *
        ∑ s, (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s) := by
  obtain ⟨s₀, hpos, hmax, hmem, hq, hrest⟩ := h
  have hπ : ∀ s, π s ∈ Q.actions s := fun s => by rw [hQ]; exact mem_univ _
  have hle := (policyValue_le_of_switch hM hγ0 hγ1 Q hπ
    (Or.inr ⟨s₀, hpos, hmax, hmem, hq, hrest⟩)).2
  set V := policyValue M γ hM hγ0 hγ1 π with hV
  set W := policyValue M γ hM hγ0 hγ1 π' with hW
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set g₀ := switchGain M γ hM hγ0 hγ1 Q π s₀ with hg₀
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨s₀⟩)
  -- every action value against `V` is at most `V` plus the maximal gain
  have hgain : ∀ s a, qValue M γ V s a ≤ V s + g₀ := by
    intro s a
    have h1 : qValue M γ V s a ≤ (Q.actions s).sup' (Q.nonempty s) (qValue M γ V s) :=
      le_sup' (qValue M γ V s) (by rw [hQ]; exact mem_univ a)
    have h2 := hmax s
    simp only [switchGain] at h2
    rw [← hV] at h2
    linarith
  -- so the Bellman residual of `V` is at most the maximal gain, and `V* - V ≤ g₀ / (1 - γ)`
  classical
  have hm_le : ∀ s, Vs s - V s ≤ g₀ / (1 - γ) :=
    (PrioritizedBackups.optimalValue_sub_le hM hγ0 hγ1).1 V g₀ fun s => by
      have h := hgain s (greedy M γ V s)
      rw [qValue_greedy] at h
      linarith
  have hE : ∑ s, (Vs s - V s) ≤ Fintype.card S * (g₀ / (1 - γ)) := by
    calc ∑ s, (Vs s - V s) ≤ ∑ _s : S, g₀ / (1 - γ) :=
          sum_le_sum fun s _ => hm_le s
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- one switch gains at least `g₀` at `s₀` and loses nowhere
  have hs₀ : V s₀ + g₀ ≤ W s₀ := by
    have h1 : qValue M γ W s₀ (π' s₀) = W s₀ :=
      congrFun (policyBellman_policyValue hM hγ0 hγ1 π') s₀
    have h2 := qValue_mono hM hγ0 hle s₀ (π' s₀)
    have h3 : g₀ = (Q.actions s₀).sup' (Q.nonempty s₀) (qValue M γ V s₀) - V s₀ := rfl
    linarith [hq]
  have hgainsum : g₀ ≤ ∑ s, (W s - V s) := by
    calc g₀ ≤ W s₀ - V s₀ := by linarith
      _ ≤ ∑ s, (W s - V s) :=
        single_le_sum (f := fun s => W s - V s) (fun s _ => sub_nonneg.2 (hle s))
          (mem_univ s₀)
  have hsplit : ∑ s, (Vs s - W s) = ∑ s, (Vs s - V s) - ∑ s, (W s - V s) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  rw [hsplit]
  have hdiv : (1 - γ) / Fintype.card S * ∑ s, (Vs s - V s) ≤ g₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    have h1 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 1 - γ)
    have h2 : (1 - γ) * (Fintype.card S * (g₀ / (1 - γ))) = g₀ * Fintype.card S := by
      field_simp [(by linarith : (1 - γ) ≠ 0)]
    linarith
  nlinarith

omit [Fintype A] in
/-- **One step of Simplex policy iteration from an admissible policy, with nonempty admissible
action sets, multiplies the sum of the value errors by at most $1 - (1 - \gamma)/n$.** For a
stochastic Markov decision process with finitely many states and actions, nonempty admissible action
sets and $0 \le \gamma < 1$, let $V(s)$ be the greatest value at $s$ of an admissible deterministic
policy. If $\pi$ is admissible and $\pi'$ arises from $\pi$ by the Simplex rule, then

$$\sum_s \big(V(s) - V^{\pi'}(s)\big) \le \Big(1 - \frac{1 - \gamma}{n}\Big)
\sum_s \big(V(s) - V^\pi(s)\big),$$

with $n$ the number of states. Transition rewards enter through
$R(s, a) = \sum_{s'} P(s, a, s') \, r(s, a, s')$.

Source: B. Scherrer, *Improved and Generalized Upper Bounds on the Complexity of Policy
Iteration*, Mathematics of Operations Research (2016), arXiv:1306.0386, Lemma 3, in substance.
Derived here: this statement. -/
theorem sum_sub_policyValue_le_of_isSimplexSwitch [Finite A] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P : UCT.Menu S A) {V : S → ℝ}
    (hV : ∀ s, IsGreatest {x | ∃ π : S → A, (∀ s, π s ∈ P.actions s) ∧
      policyValue M γ hM hγ0 hγ1 π s = x} (V s))
    {π π' : S → A} (hπ : ∀ s, π s ∈ P.actions s) (h : IsSimplexSwitch M γ hM hγ0 hγ1 P π π') :
    ∑ s, (V s - policyValue M γ hM hγ0 hγ1 π' s) ≤
      (1 - (1 - γ) / Fintype.card S) * ∑ s, (V s - policyValue M γ hM hγ0 hγ1 π s) := by
  classical
  have := Fintype.ofFinite A
  let Q : UCT.Menu S A := ⟨fun _ => univ, fun _ => univ_nonempty⟩
  obtain ⟨-, hval, hopt, -, -, -, -, hkeep, -⟩ :=
    withCopies_reduction hM hγ0 hγ1 P Q (fun _ => rfl) hπ
  have hπ' := (policyValue_le_of_switch hM hγ0 hγ1 P hπ (Or.inr h)).1
  have hVeq : V = optimalValue (withCopies M P π) γ (withCopies_stochastic hM P π) hγ0 hγ1 :=
    funext fun s => (hV s).unique (hopt s)
  have key := sum_optimalValue_sub_policyValue_le_of_isSimplexSwitch
    (withCopies_stochastic hM P π) hγ0 hγ1 Q (fun _ => rfl) ((hkeep π π' hπ).2 h)
  rw [← hVeq, hval π hπ, hval π' hπ'] at key
  exact key

end Cslib.Algorithms.Lean.MarkovDecision
