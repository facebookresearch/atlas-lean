/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy

import Mathlib.Tactic.Linarith

/-!
# Homomorphisms of Markov decision processes and optimal values

A homomorphism from a finite Markov decision process $M$ with states $S$ and actions $A$ onto a
finite process $\bar M$ with states $\bar S$ and actions $\bar A$ is a surjection
$f : S \to \bar S$ with, for each state $s$, a surjection $g_s : A \to \bar A$ such that
$\bar r(f(s), g_s(a)) = r(s, a)$ and
$\bar P(v \mid f(s), g_s(a)) = \sum_{s' : f(s') = v} P(s' \mid s, a)$ for every state $s$, action
$a$ and image state $v$. A stochastic policy $\pi$ of $M$ lifts a stochastic policy $\bar\pi$ of
$\bar M$ when $\sum_{a : g_s(a) = \bar a} \pi(a \mid s) = \bar\pi(\bar a \mid f(s))$ for every
state $s$ and image action $\bar a$.

Under a homomorphism, with $M$ stochastic and $0 \le \gamma < 1$, the image process is stochastic,
the optimal values agree, $V^*(s) = \bar V^*(f(s))$ and $Q^*(s, a) = \bar Q^*(f(s), g_s(a))$, the
value of every lift $\pi$ of $\bar\pi$ is $V^\pi(s) = \bar V^{\bar\pi}(f(s))$, so lifts of optimal
policies are optimal, and every stochastic policy of $\bar M$ has a lift.

* `IsHomomorphism`, `IsLift`: homomorphisms and lifted policies.
* `stochastic_of_isHomomorphism`: the image process is stochastic.
* `optimalValue_eq_of_isHomomorphism`: the optimal values agree.
* `stochPolicyValue_eq_of_isLift`: the values of lifted policies.
* `exists_isLift`: the existence of lifts.

## References

* B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*,
  SARA 2002.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Homomorphism

variable {S A S' B : Type*} [Fintype S] [Fintype A] [Fintype S'] [DecidableEq S'] [Fintype B]
  [DecidableEq B] {M : MDP S A ℝ} {N : MDP S' B ℝ} {f : S → S'} {g : S → A → B}

omit [Fintype A] [Fintype S'] [Fintype B] [DecidableEq B] in
/-- **Homomorphism of Markov decision processes.** For a Markov decision process $M$ with finitely
many states $S$ and actions $A$, and a process $\bar M$ with states $\bar S$, with decidable
equality, and actions $\bar A$, a map $f : S \to \bar S$ and maps $g_s : A \to \bar A$ for the
states $s$ form a homomorphism from $M$ onto $\bar M$ when $f$ and every $g_s$ are surjective,
$\bar r(f(s), g_s(a)) = r(s, a)$ and
$\bar P(v \mid f(s), g_s(a)) = \sum_{s' : f(s') = v} P(s' \mid s, a)$ for every state $s$,
action $a$ and image state $v$.

Source: B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*,
SARA 2002, in substance. -/
def IsHomomorphism (M : MDP S A ℝ) (N : MDP S' B ℝ) (f : S → S') (g : S → A → B) : Prop :=
  Function.Surjective f ∧ (∀ s, Function.Surjective (g s)) ∧
    (∀ s a, N.reward (f s) (g s a) = M.reward s a) ∧
    ∀ s a v, N.prob (f s) (g s a) v = ∑ y with f y = v, M.prob s a y

omit [Fintype S] [Fintype S'] [DecidableEq S'] in
/-- **Lifted policy.** For maps $f : S \to \bar S$ and $g_s : A \to \bar A$, with finitely many
actions and decidable equality on $\bar A$, a real function $\pi$ on the pairs of states and
actions of $M$ lifts a real function $\bar\pi$ on those of $\bar M$ when
$\sum_{a : g_s(a) = \bar a} \pi(a \mid s) = \bar\pi(\bar a \mid f(s))$ for every state $s$ and
every image action $\bar a$.

Source: B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*,
SARA 2002, in substance. -/
def IsLift (f : S → S') (g : S → A → B) (π : S → A → ℝ) (π' : S' → B → ℝ) : Prop :=
  ∀ s b, ∑ a with g s a = b, π s a = π' (f s) b

omit [Fintype A] [Fintype B] [DecidableEq B] in
-- A sum over the states of `p y` times a function of `f y` is a sum over the fibers of `f`.
private theorem sum_mul_comp (p : S → ℝ) (W : S' → ℝ) :
    ∑ y, p y * W (f y) = ∑ v, (∑ y with f y = v, p y) * W v := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun y => p y * W (f y))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]

omit [Fintype A] [Fintype B] [DecidableEq B] in
/-- **Under a homomorphism of finite Markov decision processes, the image of a process with
stochastic transitions has stochastic transitions.** If $M$ has stochastic transitions and
$(f, g)$ is a homomorphism from $M$ onto $\bar M$, the transition values of $\bar M$ are
nonnegative and sum to $1$ over the image states.

Source: derived here. -/
theorem stochastic_of_isHomomorphism (hM : M.Stochastic) (h : IsHomomorphism M N f g) :
    N.Stochastic := by
  obtain ⟨hf, hg, -, hp⟩ := h
  refine ⟨fun u b v => ?_, fun u b => ?_⟩ <;> obtain ⟨s, rfl⟩ := hf u <;> obtain ⟨a, rfl⟩ := hg s b
  · rw [hp]
    exact Finset.sum_nonneg fun y _ => hM.1 s a y
  · simp only [hp]
    rw [Finset.sum_fiberwise Finset.univ f (M.prob s a), hM.2 s a]

omit [Fintype A] [Fintype B] [DecidableEq B] in
-- The action values of a lifted function are the action values of the image process at the
-- images of the state and the action.
private theorem qValue_comp (h : IsHomomorphism M N f g) (γ : ℝ) (W : S' → ℝ) (s : S) (a : A) :
    qValue M γ (fun y => W (f y)) s a = qValue N γ W (f s) (g s a) := by
  simp only [qValue]
  rw [sum_mul_comp (f := f) (M.prob s a) W, h.2.2.1]
  simp only [h.2.2.2]

omit [DecidableEq B] in
/-- **For a homomorphism of finite Markov decision processes with stochastic transitions and
nonempty actions, and $0 \le \gamma < 1$, the optimal values agree.** If $M$ has stochastic
transitions and $(f, g)$ is a homomorphism from $M$ onto $\bar M$, then for every state $s$ and
action $a$, $V^*(s) = \bar V^*(f(s))$ and $Q^*(s, a) = \bar Q^*(f(s), g_s(a))$, where $V^*$,
$\bar V^*$ are the optimal values with discount $\gamma$ and $Q^*$, $\bar Q^*$ the optimal action
values.

Source: B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*,
SARA 2002, in substance. -/
theorem optimalValue_eq_of_isHomomorphism [Nonempty A] [Nonempty B] (hM : M.Stochastic)
    (h : IsHomomorphism M N f g) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ s, optimalValue M γ hM hγ0 hγ1 s =
      optimalValue N γ (stochastic_of_isHomomorphism hM h) hγ0 hγ1 (f s)) ∧
    ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a =
      qValue N γ (optimalValue N γ (stochastic_of_isHomomorphism hM h) hγ0 hγ1) (f s) (g s a) := by
  set W := optimalValue N γ (stochastic_of_isHomomorphism hM h) hγ0 hγ1
  have hW : ∀ u, Finset.univ.sup' Finset.univ_nonempty (qValue N γ W u) = W u :=
    fun u => congrFun (bellman_optimalValue (stochastic_of_isHomomorphism hM h) hγ0 hγ1) u
  -- The lifted optimal value of the image process is a fixed point of the Bellman operator.
  have hfix : bellman M γ (fun y => W (f y)) = fun y => W (f y) := funext fun s => by
    rw [← hW (f s)]
    simp only [bellman, qValue_comp h]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => Finset.le_sup' (qValue N γ W (f s))
      (Finset.mem_univ (g s a))) (Finset.sup'_le _ _ fun b _ => ?_)
    obtain ⟨a, rfl⟩ := h.2.1 s b
    exact Finset.le_sup' (fun a => qValue N γ W (f s) (g s a)) (Finset.mem_univ a)
  have hV := eq_optimalValue_of_bellman_eq hM hγ0 hγ1 hfix
  exact ⟨fun s => by rw [← hV], fun s a => by rw [← hV, qValue_comp h]⟩

/-- **For a homomorphism of finite Markov decision processes with stochastic transitions and
nonempty actions, and $0 \le \gamma < 1$, a lift of a policy has the lifted value, and lifts of
optimal policies are optimal.** If $M$ has stochastic transitions, $(f, g)$ is a homomorphism
from $M$ onto $\bar M$, $\bar\pi$ is a stochastic policy of $\bar M$ and $\pi$ a stochastic
policy of $M$ that lifts it, then $V^\pi(s) = \bar V^{\bar\pi}(f(s))$ for every state $s$; if
moreover $\bar V^{\bar\pi} = \bar V^*$, then $V^\pi = V^*$.

Source: B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*,
SARA 2002, in substance. -/
theorem stochPolicyValue_eq_of_isLift [Nonempty A] [Nonempty B] (hM : M.Stochastic)
    (h : IsHomomorphism M N f g) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π' : S' → B → ℝ}
    (hπ' : IsRowStochastic π') {π : S → A → ℝ} (hπ : IsRowStochastic π) (hl : IsLift f g π π') :
    (∀ s, stochPolicyValue M γ hM hγ0 hγ1 π hπ s =
      stochPolicyValue N γ (stochastic_of_isHomomorphism hM h) hγ0 hγ1 π' hπ' (f s)) ∧
    (stochPolicyValue N γ (stochastic_of_isHomomorphism hM h) hγ0 hγ1 π' hπ' =
        optimalValue N γ (stochastic_of_isHomomorphism hM h) hγ0 hγ1 →
      stochPolicyValue M γ hM hγ0 hγ1 π hπ = optimalValue M γ hM hγ0 hγ1) := by
  have hN := stochastic_of_isHomomorphism hM h
  set W := stochPolicyValue N γ hN hγ0 hγ1 π' hπ'
  have hW : ∀ u, W u = ∑ b, π' u b * qValue N γ W u b := stochPolicyValue_eq hN hγ0 hγ1 hπ'
  have hfix : ∀ s, W (f s) = ∑ a, π s a * qValue M γ (fun y => W (f y)) s a := fun s => by
    rw [hW (f s)]
    simp only [qValue_comp h]
    rw [← Finset.sum_fiberwise Finset.univ (g s) (fun a => π s a * qValue N γ W (f s) (g s a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hl s b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
  have hV := eq_stochPolicyValue hM hγ0 hγ1 hπ hfix
  refine ⟨fun s => by rw [← hV], fun hopt => ?_⟩
  rw [← hV, hopt]
  exact funext fun s => ((optimalValue_eq_of_isHomomorphism hM h hγ0 hγ1).1 s).symm

omit [Fintype S] [Fintype S'] [DecidableEq S'] in
/-- **For maps $g_s$ onto a finite set of actions, every stochastic policy of the image process has
a stochastic lift.** If every $g_s$ is surjective and $\bar\pi$ is a stochastic policy of $\bar M$,
the policy $\pi(a \mid s) = \bar\pi(g_s(a) \mid f(s)) / n_s(g_s(a))$, where $n_s(\bar a)$ is the
number of actions $a$ with $g_s(a) = \bar a$, is a stochastic policy of $M$ that lifts $\bar\pi$.

Source: B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*,
SARA 2002, in substance. -/
theorem exists_isLift (hg : ∀ s, Function.Surjective (g s)) {π' : S' → B → ℝ}
    (hπ' : IsRowStochastic π') :
    ∃ π : S → A → ℝ, IsRowStochastic π ∧ IsLift f g π π' := by
  -- Spread the mass of each image action uniformly over its preimages.
  set c : S → B → ℝ := fun s b => ((Finset.univ.filter fun a => g s a = b).card : ℝ)
  have hc : ∀ s b, 0 < c s b := fun s b => by
    obtain ⟨a, ha⟩ := hg s b
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩)
  have hl : IsLift f g (fun s a => π' (f s) (g s a) / c s (g s a)) π' := fun s b => by
    dsimp only
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
      nsmul_eq_mul]
    exact mul_div_cancel₀ _ (hc s b).ne'
  refine ⟨_, ⟨fun s a => div_nonneg (hπ'.1 _ _) (hc s _).le, fun s => ?_⟩, hl⟩
  rw [← Finset.sum_fiberwise Finset.univ (g s), Finset.sum_congr rfl fun b _ => hl s b]
  exact hπ'.2 (f s)

end Cslib.Algorithms.Lean.MarkovDecision.Homomorphism
