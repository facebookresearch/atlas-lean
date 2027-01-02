/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy

/-!
# Communicating Markov decision processes

A Markov decision process with a finite nonempty state set, a finite nonempty action set available
at every state and stochastic transitions is communicating, or strongly connected, when for every
ordered pair of states $s, s'$ some randomized history-dependent policy $\pi$ and some integer
$t \ge 2$ give $\mathbb{P}^\pi_{s,t}(S_t = s') > 0$, where $\mathbb{P}^\pi_{s,t}$ is the law of the
first $t$ states and the intervening actions from the initial state $S_1 = s$.

**Setting.** Histories, randomized history-dependent policies and their trajectory laws are
those of `HistoryPolicy`, with every action available at every state. A history with $t - 1$
transitions holds the first $t$ states and the $t - 1$ intervening actions, so
$\mathbb{P}^\pi_{s,t}$ is the trajectory law with $t - 1$ transitions, and $S_t$ is the last state
of the history. The ordered pairs include $s' = s$.

* `reachProb`, `IsCommunicatingByHistories`: the probability $\mathbb{P}^\pi_{s,t}(S_t = s')$ and
  the definition.
* `reachProb_pos_iff`: that probability is positive exactly when some history with $t - 1$
  transitions that ends in $s'$ has positive mass.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), Section
  38.1, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-- **The probability of being in $s'$ at time $t$.** For a stochastic process, a randomized
history-dependent policy $\pi$, an initial state $s$ and a time $t$, the probability
$\mathbb{P}^\pi_{s,t}(S_t = s')$ under the law of the first $t$ states and the intervening actions
from $S_1 = s$: the total mass of the histories with $t - 1$ transitions that end in $s'$. At
$t = 0$ it is read as at $t = 1$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Section 38.1, in substance. Introduced here, as notation: this definition. -/
noncomputable def reachProb (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s s' : S) (t : ℕ) : ℝ :=
  ∑ h : History S A (t - 1), if History.last (t - 1) h = s' then (π.law M hM s (t - 1) h).toReal
    else 0

/-- **Communicating Markov decision process.** A Markov decision process with finitely many states
and actions, every action available at every state and stochastic transitions is communicating when
for every ordered pair of states $s, s'$, equal ones included, there are a randomized
history-dependent policy $\pi$ and an integer $t \ge 2$ with $\mathbb{P}^\pi_{s,t}(S_t = s') > 0$,
the probability of being in $s'$ at time $t$ from $S_1 = s$. The sets of states and actions are
meant nonempty; without states the condition is empty and holds.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Section 38.1, in substance. Introduced here, as notation: this definition. -/
def IsCommunicatingByHistories (M : MDP S A ℝ) (hM : M.Stochastic) : Prop :=
  ∀ s s' : S, ∃ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (t : ℕ), 2 ≤ t ∧
    0 < reachProb M hM π s s' t

variable {M : MDP S A ℝ} {hM : M.Stochastic}

/-- **For a Markov decision process with stochastic transitions, a randomized history-dependent
policy and an initial state $s$, the probability of being in $s'$ at time $t$ is positive exactly
when some history with $t - 1$ transitions that ends in $s'$ has positive mass under the law of the
histories from $s$.**

Source: derived here. -/
theorem reachProb_pos_iff (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s s' : S)
    (t : ℕ) : 0 < reachProb M hM π s s' t ↔
      ∃ h : History S A (t - 1), History.last (t - 1) h = s' ∧ π.law M hM s (t - 1) h ≠ 0 := by
  unfold reachProb
  rw [Finset.sum_pos_iff_of_nonneg (fun h _ => by split_ifs <;> simp)]
  constructor
  · rintro ⟨h, -, hpos⟩
    by_cases hh : History.last (t - 1) h = s'
    · rw [ite_eq_left hh] at hpos
      exact ⟨h, hh, fun h0 => by simp [h0] at hpos⟩
    · rw [ite_eq_right hh] at hpos
      exact absurd hpos (lt_irrefl 0)
  · rintro ⟨h, hh, hne⟩
    refine ⟨h, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left hh]
    exact ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)

end Cslib.Algorithms.Lean.MarkovDecision
