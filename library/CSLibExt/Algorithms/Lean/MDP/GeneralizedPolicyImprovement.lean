/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Generalized policy improvement

Over the setting of `ValueIteration.lean` (finite states and actions, stochastic transitions,
real rewards, `0 ≤ γ < 1`), let `π i`, for `i` in a finite nonempty index type `ι`, be
deterministic policies, and let `Q i` be approximations of their action values
`qValue M γ (policyValue … (π i))` with sup-norm error at most `ε`. A policy `π'` that in every
state takes an action maximizing `max_i Q i s a` improves on the whole family up to the
approximation error:

* `sup'_policyValue_le_policyValue_add_of_gpi`: `max_i V^{π i}(s) ≤ V^{π'}(s) + 2 ε / (1 - γ)` in
  every state;
* `sup'_qValue_le_qValue_add_of_gpi`: `max_i Q^{π i}(s, a) ≤ Q^{π'}(s, a) + 2 γ ε / (1 - γ)` for
  every state and action;
* `exists_gpi`: such a policy exists for every family of approximations.

With one policy, `ε = 0` and exact action values, `π'` is greedy for the policy's value and the
first bound is the policy improvement theorem `policyValue_le_policyValue_improve`.

## Implementation notes

The policy `π'` is any policy with `max_i Q i s a ≤ max_i Q i s (π' s)` for all `s` and `a`; the
maxima are `Finset.sup'` over `Finset.univ`. The proof shows that `W - 2 ε / (1 - γ)`, where
`W = max_i V^{π i}`, lies below its image under the Bellman operator of `π'`, and concludes with
`le_policyValue_of_le_policyBellman`. The action-value bound applies one more Bellman step.

## References

* A. Barreto, W. Dabney, R. Munos, J. J. Hunt, T. Schaul, H. van Hasselt and D. Silver,
  *Successor Features for Transfer in Reinforcement Learning*, NeurIPS 2017 (not read;
  unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A ι : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype ι] [Nonempty ι]
  {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype S] [Fintype A] in
-- For every family of approximate action values, some deterministic policy takes in every state
-- an action maximizing their pointwise maximum.
theorem exists_gpi [Finite A] (Q : ι → S → A → ℝ) :
    ∃ π' : S → A, ∀ s a, Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s a) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s (π' s)) := by
  have := Fintype.ofFinite A
  choose π' hπ' using fun s => Finset.univ.exists_max_image
    (fun a => Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s a)) Finset.univ_nonempty
  exact ⟨π', fun s a => (hπ' s).2 a (Finset.mem_univ a)⟩

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

omit [Fintype A] [Nonempty A] in
/-- **Generalized policy improvement.** Let $M$ be a Markov decision process with a finite set of
states $S$, a set of actions $A$, real rewards $r(s, a)$ and stochastic
transition probabilities $P(s, a, s')$, and let $0 \le \gamma < 1$. Let $\pi_i$, for $i$ in a
finite nonempty index set $I$, be deterministic stationary policies with values $V^{\pi_i}$ and
action values $Q^{\pi_i}(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \, V^{\pi_i}(s')$. Let
$\tilde Q_i$, for $i \in I$, be real functions of a state and an action with
$|\tilde Q_i(s, a) - Q^{\pi_i}(s, a)| \le \varepsilon$ for all $i$, $s$ and $a$, and let $\pi$ be
a deterministic stationary policy that is greedy for their maximum:
$\max_{i \in I} \tilde Q_i(s, a) \le \max_{i \in I} \tilde Q_i(s, \pi(s))$ for every state $s$
and action $a$. Then for every state $s$,
$$\max_{i \in I} V^{\pi_i}(s) \le V^\pi(s) + \frac{2 \varepsilon}{1 - \gamma}.$$
For a single policy $\pi_1$, with $\varepsilon = 0$ and $\tilde Q_1 = Q^{\pi_1}$, the policy
$\pi$ is greedy for $V^{\pi_1}$ and the bound is the policy improvement theorem.

Source: derived here. Background: A. Barreto, W. Dabney, R. Munos, J. J. Hunt, T. Schaul,
H. van Hasselt and D. Silver, *Successor Features for Transfer in Reinforcement Learning*,
NeurIPS 2017 (not read; unverified). -/
theorem sup'_policyValue_le_policyValue_add_of_gpi (π : ι → S → A) (Q : ι → S → A → ℝ)
    {ε : ℝ} (hQ : ∀ i s a, |Q i s a - qValue M γ (policyValue M γ hM hγ0 hγ1 (π i)) s a| ≤ ε)
    (π' : S → A)
    (hπ' : ∀ s a, Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s a) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s (π' s)))
    (s : S) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => policyValue M γ hM hγ0 hγ1 (π i) s) ≤
      policyValue M γ hM hγ0 hγ1 π' s + 2 * ε / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  let W : S → ℝ := fun s => Finset.univ.sup' Finset.univ_nonempty
    (fun i => policyValue M γ hM hγ0 hγ1 (π i) s)
  have hW : ∀ s, W s = Finset.univ.sup' Finset.univ_nonempty
      (fun i => policyValue M γ hM hγ0 hγ1 (π i) s) := fun _ => rfl
  have hVW : ∀ i, policyValue M γ hM hγ0 hγ1 (π i) ≤ W := fun i s =>
    Finset.le_sup' (fun j => policyValue M γ hM hγ0 hγ1 (π j) s) (Finset.mem_univ i)
  -- Every policy of the family satisfies its Bellman equation.
  have hfix : ∀ i s, policyValue M γ hM hγ0 hγ1 (π i) s =
      qValue M γ (policyValue M γ hM hγ0 hγ1 (π i)) s (π i s) := fun i s =>
    (congrFun (policyBellman_policyValue hM hγ0 hγ1 (π i)) s).symm
  -- `W - 2 ε / (1 - γ)` lies below its image under the Bellman operator of `π'`.
  have key : (fun s => W s - 2 * ε / (1 - γ)) ≤
      policyBellman M γ π' (fun s => W s - 2 * ε / (1 - γ)) := by
    intro s
    have hshift : policyBellman M γ π' (fun s => W s - 2 * ε / (1 - γ)) s =
        qValue M γ W s (π' s) - γ * (2 * ε / (1 - γ)) := by
      simp only [policyBellman, qValue, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hM.2 s (π' s), one_mul]
      ring
    -- The maximum of the approximations at the chosen action is at least `W s - ε`.
    have hlow : W s ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s (π' s)) + ε := by
      rw [hW]
      refine Finset.sup'_le _ _ fun j _ => ?_
      have h1 := (abs_le.1 (hQ j s (π j s))).1
      have h2 : Q j s (π j s) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s (π j s)) :=
        Finset.le_sup' (fun i => Q i s (π j s)) (Finset.mem_univ j)
      have h3 := hπ' s (π j s)
      have h4 := hfix j s
      linarith
    -- The action value of `W` at the chosen action is at least that maximum minus `ε`.
    have hup : Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s (π' s)) ≤
        qValue M γ W s (π' s) + ε := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have h1 := (abs_le.1 (hQ i s (π' s))).2
      have h2 := qValue_mono hM hγ0 (hVW i) s (π' s)
      linarith
    have hc : 2 * ε / (1 - γ) - γ * (2 * ε / (1 - γ)) = 2 * ε := by
      field_simp
    change W s - 2 * ε / (1 - γ) ≤ policyBellman M γ π' (fun s => W s - 2 * ε / (1 - γ)) s
    rw [hshift]
    linarith
  have h : W s - 2 * ε / (1 - γ) ≤ policyValue M γ hM hγ0 hγ1 π' s :=
    le_policyValue_of_le_policyBellman hM hγ0 hγ1 π' key s
  rw [← hW]
  linarith

omit [Fintype A] [Nonempty A] in
/-- **Generalized policy improvement for action values.** Let $M$ be a Markov decision process
with a finite set of states $S$, a set of actions $A$, real rewards $r(s, a)$
and stochastic transition probabilities $P(s, a, s')$, and let $0 \le \gamma < 1$. Let $\pi_i$,
for $i$ in a finite nonempty index set $I$, be deterministic stationary policies with values
$V^{\pi_i}$, and write
$Q^{\sigma}(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \, V^{\sigma}(s')$ for the action
values of a deterministic stationary policy $\sigma$. Let $\tilde Q_i$, for $i \in I$, be real
functions of a state and an action with $|\tilde Q_i(s, a) - Q^{\pi_i}(s, a)| \le \varepsilon$
for all $i$, $s$ and $a$, and let $\pi$ be a deterministic stationary policy with
$\max_{i \in I} \tilde Q_i(s, a) \le \max_{i \in I} \tilde Q_i(s, \pi(s))$ for every state $s$
and action $a$. Then for every state $s$ and action $a$,
$$\max_{i \in I} Q^{\pi_i}(s, a) \le Q^\pi(s, a) + \frac{2 \gamma \varepsilon}{1 - \gamma}.$$

Source: derived here. Background: A. Barreto, W. Dabney, R. Munos, J. J. Hunt, T. Schaul,
H. van Hasselt and D. Silver, *Successor Features for Transfer in Reinforcement Learning*,
NeurIPS 2017 (not read; unverified). -/
theorem sup'_qValue_le_qValue_add_of_gpi (π : ι → S → A) (Q : ι → S → A → ℝ)
    {ε : ℝ} (hQ : ∀ i s a, |Q i s a - qValue M γ (policyValue M γ hM hγ0 hγ1 (π i)) s a| ≤ ε)
    (π' : S → A)
    (hπ' : ∀ s a, Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s a) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => Q i s (π' s)))
    (s : S) (a : A) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i => qValue M γ (policyValue M γ hM hγ0 hγ1 (π i)) s a) ≤
      qValue M γ (policyValue M γ hM hγ0 hγ1 π') s a + 2 * γ * ε / (1 - γ) := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hle : policyValue M γ hM hγ0 hγ1 (π i) ≤
      fun s' => policyValue M γ hM hγ0 hγ1 π' s' + 2 * ε / (1 - γ) := fun s' =>
    (Finset.le_sup' (fun j => policyValue M γ hM hγ0 hγ1 (π j) s') (Finset.mem_univ i)).trans
      (sup'_policyValue_le_policyValue_add_of_gpi hM hγ0 hγ1 π Q hQ π' hπ' s')
  have h := qValue_mono hM hγ0 hle s a
  have hshift : qValue M γ (fun s' => policyValue M γ hM hγ0 hγ1 π' s' + 2 * ε / (1 - γ)) s a =
      qValue M γ (policyValue M γ hM hγ0 hγ1 π') s a + γ * (2 * ε / (1 - γ)) := by
    simp only [qValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 s a, one_mul]
    ring
  rw [hshift] at h
  have hc : γ * (2 * ε / (1 - γ)) = 2 * γ * ε / (1 - γ) := by ring
  linarith

end Cslib.Algorithms.Lean.MarkovDecision
