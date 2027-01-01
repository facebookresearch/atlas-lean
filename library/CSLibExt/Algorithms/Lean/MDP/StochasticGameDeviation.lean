/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Tactic

/-!
# Stochastic games and the decision problem of one player

In a stochastic game, finitely many players act together in each state of a finite set: each player
$i$ takes an action in a finite set $A_i$, gets a reward $r_i(s, a)$ that depends on the state $s$
and on the joint action $a$, and the state then moves to $s'$ with probability $P(s, a, s')$. A
stationary profile gives each player a stationary randomized policy, and the players draw their
actions independently. The value of player $i$ is its expected discounted sum of rewards, with a
discount $0 \le \gamma < 1$. When the other players keep their policies, player $i$ faces a Markov
decision process, its decision problem; this module defines it and shows that a profile is a
stationary Nash equilibrium exactly when each player's value is the optimal value of its decision
problem. A deviation is another stationary randomized policy.

* `StochasticGame`, `Stochastic`, `toMDP`: the game, its stochastic transitions, and the Markov
  decision process on joint actions with the rewards of one player.
* `Profile`, `joint`, `value`, `IsStationaryNash`: stationary profiles, the joint policy that draws
  the actions independently, the values, and stationary Nash equilibria.
* `deviationWeight`, `deviationMDP`: the decision problem $M_i(x)$ of player $i$ against a profile
  $x$, which does not depend on the policy of player $i$ (`deviationMDP_update`).
* `value_update`, `value_eq_stochValue`: the value of a deviation of player $i$ is the value of its
  policy in $M_i(x)$.
* `isStationaryNash_iff`: for finite nonempty action sets, $x$ is a stationary Nash equilibrium
  exactly when every value of a player is the optimal value of its decision problem.

**Reading.** The best a player can do against stationary opponents, with stationary randomized
deviations, is the optimal value of a Markov decision process, and a deterministic policy attains
it. Deviations that depend on the history and undiscounted payoffs are not treated.

## References

* L. S. Shapley, *Stochastic games*, Proceedings of the National Academy of Sciences of the United
  States of America 39 (1953).
* A. M. Fink, *Equilibrium in a stochastic n-person game*, Journal of Science of the Hiroshima
  University, Series A-I 28 (1964).
* M. Takahashi, *Equilibrium points of stochastic non-cooperative n-person games*, Journal of
  Science of the Hiroshima University, Series A-I 28 (1964).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.StochasticGames

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy Finset Convexity Matrix

/-- **Stochastic game.** A stochastic game with players $I$, states $S$ and action sets $A_i$ gives
each player $i$ a reward $r_i(s, a)$ in each state $s$ for each joint action $a = (a_j)_{j \in I}$,
and the probability $P(s, a, s')$ of moving from $s$ to $s'$ when the players take the joint action
$a$. No condition is imposed here.

Source: in substance, L. S. Shapley, *Stochastic games*, Proceedings of the National Academy of
Sciences of the United States of America 39 (1953). -/
structure StochasticGame (ι S : Type*) (A : ι → Type*) where
  /-- The reward of player $i$ in state $s$ for the joint action $a$. -/
  reward : ι → S → (∀ i, A i) → ℝ
  /-- The probability of moving from $s$ to $s'$ under the joint action $a$. -/
  prob : S → (∀ i, A i) → S → ℝ

namespace StochasticGame

variable {ι S : Type*} {A : ι → Type*}

/-- **Stochastic transitions.** For a finite set of states, a stochastic game has stochastic
transitions when $P(s, a, s') \ge 0$ for all states $s, s'$ and joint actions $a$, and
$\sum_{s'} P(s, a, s') = 1$ for every state $s$ and joint action $a$.

Source: introduced here. -/
def Stochastic [Fintype S] (G : StochasticGame ι S A) : Prop :=
  (∀ s a s', 0 ≤ G.prob s a s') ∧ ∀ s a, ∑ s', G.prob s a s' = 1

/-- **The game seen by one player.** For a stochastic game and a player $i$, the Markov decision
process whose actions are the joint actions, with the rewards $r_i(s, a)$ of player $i$ and the
transitions of the game.

Source: introduced here. -/
def toMDP (G : StochasticGame ι S A) (i : ι) : MDP S (∀ i, A i) ℝ where
  reward := G.reward i
  prob := G.prob

/-- **For a finite set of states and stochastic transitions, the game seen by one player is a
stochastic Markov decision process.** For a stochastic game with finitely many states and stochastic
transitions, and a player $i$, the Markov decision process with the rewards of player $i$ is
stochastic.

Source: derived here. -/
theorem toMDP_stochastic [Fintype S] {G : StochasticGame ι S A} (hG : G.Stochastic) (i : ι) :
    (G.toMDP i).Stochastic :=
  hG

/-- **Stationary profile.** For players $I$, states $S$ and action sets $A_i$, a stationary profile
gives each player $i$ a stationary randomized policy: a probability law on $A_i$ in each state.

Source: introduced here. -/
abbrev Profile (S : Type*) (A : ι → Type*) := ∀ i, StochasticPolicy S (A i)

section Joint

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- **Joint policy of a profile.** For finitely many players with finite action sets and a
stationary profile $x$, the stationary randomized policy on joint actions that, in each state $s$,
draws the actions of the players independently: the joint action $a$ has probability
$\prod_j x_j(a_j \mid s)$.

Source: introduced here. -/
noncomputable def joint (x : Profile S A) : StochasticPolicy S (∀ i, A i) := fun s =>
  { weights := Finsupp.equivFunOnFinite.symm fun a => ∏ i, (x i).prob s (a i)
    nonneg := fun a => by
      simpa using prod_nonneg fun i _ => (x i).prob_nonneg s (a i)
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [← Fintype.prod_sum]
      simp [sum_prob] }

/-- **For finitely many players with finite action sets, the joint policy of a profile gives each
joint action the product of the probabilities of its actions.** For a stationary profile $x$, a
state $s$ and a joint action $a$, the joint policy of $x$ takes $a$ in $s$ with probability
$\prod_j x_j(a_j \mid s)$.

Source: derived here. -/
theorem joint_prob (x : Profile S A) (s : S) (a : ∀ i, A i) :
    (joint x).prob s a = ∏ i, (x i).prob s (a i) :=
  rfl

omit [∀ i, Fintype (A i)] in
-- A product in which the factor of player `i` is replaced.
private theorem prod_update (F : ∀ j, A j → ℝ) (i : ι) (c : A i → ℝ) (a : ∀ j, A j) :
    ∏ j, Function.update F i c j (a j) = c (a i) * ∏ j ∈ univ.erase i, F j (a j) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [Fintype ι] [∀ i, Fintype (A i)] in
-- The action probabilities of a profile in which player `i` changes its policy.
private theorem prob_update (x : Profile S A) (i : ι) (y : StochasticPolicy S (A i)) (s : S) :
    (fun j => (Function.update x i y j).prob s) =
      Function.update (fun j => (x j).prob s) i (y.prob s) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

variable [∀ i, DecidableEq (A i)]

/-- **Weight of a joint action when one player takes a fixed action.** For finitely many players
with finite action sets, a stationary profile $x$, a player $i$, a state $s$, an action $b$ of
player $i$ and a joint action $a$, the probability of $a$ in $s$ when player $i$ takes $b$ and every
other player $j$ follows $x_j$: $[a_i = b] \prod_{j \ne i} x_j(a_j \mid s)$.

Source: introduced here. -/
def deviationWeight (x : Profile S A) (i : ι) (s : S) (b : A i) (a : ∀ j, A j) : ℝ :=
  ∏ j, Function.update (fun j => (x j).prob s) i (fun c => if c = b then 1 else 0) j (a j)

/-- **Decision problem of one player against a stationary profile.** For a stochastic game with
finitely many players and finite action sets, a stationary profile $x$ and a player $i$, the Markov
decision process $M_i(x)$ with the actions of player $i$ in which the action $b$ in state $s$ gives
the reward $\sum_a w(a) r_i(s, a)$ and moves to $s'$ with probability $\sum_a w(a) P(s, a, s')$,
where $w(a)$ is the weight of the joint action $a$ when player $i$ takes $b$ and the others follow
$x$. It does not depend on the policy of player $i$ in $x$.

Source: in substance, A. M. Fink, *Equilibrium in a stochastic n-person game*, Journal of Science of
the Hiroshima University, Series A-I 28 (1964), and M. Takahashi, *Equilibrium points of stochastic
non-cooperative n-person games*, Journal of Science of the Hiroshima University, Series A-I 28
(1964). -/
def deviationMDP (G : StochasticGame ι S A) (x : Profile S A) (i : ι) : MDP S (A i) ℝ where
  reward s b := ∑ a, deviationWeight x i s b a * G.reward i s a
  prob s b s' := ∑ a, deviationWeight x i s b a * G.prob s a s'

omit [∀ i, Fintype (A i)] in
/-- **For finitely many players with finite action sets, the weights of the joint actions are
nonnegative.** For a stationary profile $x$, a player $i$, a state $s$ and an action $b$ of player
$i$, every joint action has a nonnegative weight when player $i$ takes $b$.

Source: derived here. -/
theorem deviationWeight_nonneg (x : Profile S A) (i : ι) (s : S) (b : A i) (a : ∀ j, A j) :
    0 ≤ deviationWeight x i s b a := by
  rw [deviationWeight, prod_update]
  exact mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun j _ => (x j).prob_nonneg s _)

omit [∀ i, Fintype (A i)] in
/-- **For finitely many players with finite action sets, the weight of a joint action when player
$i$ takes $b$ is $[a_i = b] \prod_{j \ne i} x_j(a_j \mid s)$.** For a stationary profile $x$, a
player $i$, a state $s$, an action $b$ of player $i$ and a joint action $a$, the weight of $a$ is
$1$ times the product of the probabilities $x_j(a_j \mid s)$ of the other players when $a_i = b$,
and $0$ otherwise.

Source: derived here. -/
theorem deviationWeight_eq (x : Profile S A) (i : ι) (s : S) (b : A i) (a : ∀ j, A j) :
    deviationWeight x i s b a =
      (if a i = b then 1 else 0) * ∏ j ∈ univ.erase i, (x j).prob s (a j) :=
  prod_update _ i _ a

/-- **For finitely many players with finite action sets, the weights of the joint actions when
player $i$ takes $b$ add up to $1$.** For a stationary profile $x$, a player $i$, a state $s$ and an
action $b$ of player $i$, the weights of all joint actions add up to $1$.

Source: derived here. -/
theorem sum_deviationWeight (x : Profile S A) (i : ι) (s : S) (b : A i) :
    ∑ a, deviationWeight x i s b a = 1 := by
  simp only [deviationWeight]
  rw [← Fintype.prod_sum]
  refine prod_eq_one fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h, sum_prob]

/-- **For finitely many players with finite action sets, averaging the weights over a policy of
player $i$ gives the joint policy of the profile in which player $i$ follows that policy.** For a
stationary profile $x$, a player $i$, a stationary randomized policy $y$ of player $i$, a state $s$
and a joint action $a$, $\sum_b y(b \mid s) w_b(a)$ is the probability of $a$ in $s$ under the joint
policy of the profile in which player $i$ follows $y$ and the others follow $x$, where $w_b(a)$ is
the weight of $a$ when player $i$ takes $b$.

Source: derived here. -/
theorem sum_mul_deviationWeight (x : Profile S A) (i : ι) (y : StochasticPolicy S (A i))
    (s : S) (a : ∀ j, A j) :
    ∑ b, y.prob s b * deviationWeight x i s b a =
      (joint (Function.update x i y)).prob s a := by
  rw [joint_prob]
  have h := congrArg (fun F => ∏ j, F j (a j)) (prob_update x i y s)
  simp only at h
  rw [h, prod_update]
  simp only [deviationWeight, prod_update, ← mul_assoc, ← sum_mul]
  congr 1
  simp

/-- **For finitely many players with finite action sets, the decision problem of player $i$ does not
depend on the policy of player $i$.** For a stochastic game, a stationary profile $x$, a player $i$
and a stationary randomized policy $y$ of player $i$, the decision problem of player $i$ against the
profile in which player $i$ follows $y$ is the decision problem of player $i$ against $x$.

Source: derived here. -/
theorem deviationMDP_update (G : StochasticGame ι S A) (x : Profile S A) (i : ι)
    (y : StochasticPolicy S (A i)) :
    G.deviationMDP (Function.update x i y) i = G.deviationMDP x i := by
  have h : ∀ s c, Function.update (fun j => (Function.update x i y j).prob s) i c =
      Function.update (fun j => (x j).prob s) i c := fun s c => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp [deviationMDP, deviationWeight, h]

variable [Fintype S]

/-- **For finitely many players and states, finite action sets and stochastic transitions, the
decision problem of one player is a stochastic Markov decision process.** For a stochastic game with
stochastic transitions, a stationary profile $x$ and a player $i$, the decision problem $M_i(x)$ is
stochastic.

Source: derived here. -/
theorem deviationMDP_stochastic {G : StochasticGame ι S A} (hG : G.Stochastic) (x : Profile S A)
    (i : ι) : (G.deviationMDP x i).Stochastic := by
  refine ⟨fun s b s' => sum_nonneg fun a _ => mul_nonneg (deviationWeight_nonneg x i s b a)
    (hG.1 s a s'), fun s b => ?_⟩
  simp only [deviationMDP]
  rw [Finset.sum_comm]
  simp [← mul_sum, hG.2, sum_deviationWeight]

end Joint

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype S] [DecidableEq S]

/-- **Value of a stationary profile.** For a stochastic game with finitely many players and states,
finite action sets and stochastic transitions, a discount $0 \le \gamma < 1$, a stationary profile
$x$ and a player $i$, the expected discounted sum of the rewards of player $i$ from each state when
the players follow $x$: the value of the joint policy of $x$ in the Markov decision process with the
rewards of player $i$.

Source: introduced here. -/
noncomputable def value (G : StochasticGame ι S A) (hG : G.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (x : Profile S A) (i : ι) : S → ℝ :=
  stochValue (G.toMDP i) γ (toMDP_stochastic hG i) hγ0 hγ1 (joint x)

/-- **Stationary Nash equilibrium.** For a stochastic game with finitely many players and states,
finite action sets, stochastic transitions and $0 \le \gamma < 1$, a stationary profile $x$ is a
stationary Nash equilibrium when no player $i$ gains in any state by a deviation: for every
stationary randomized policy $y$ of player $i$ and every state $s$, the value of player $i$ at $s$
when it follows $y$ and the others follow $x$ is at most its value at $s$ under $x$. A deviation is
another stationary randomized policy.

Source: in substance, A. M. Fink, *Equilibrium in a stochastic n-person game*, Journal of Science of
the Hiroshima University, Series A-I 28 (1964), and M. Takahashi, *Equilibrium points of stochastic
non-cooperative n-person games*, Journal of Science of the Hiroshima University, Series A-I 28
(1964). -/
def IsStationaryNash (G : StochasticGame ι S A) (hG : G.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (x : Profile S A) : Prop :=
  ∀ i (y : StochasticPolicy S (A i)) s,
    G.value hG hγ0 hγ1 (Function.update x i y) i s ≤ G.value hG hγ0 hγ1 x i s

-- Two Markov reward processes with the same kernel and reward have the same value.
private theorem mrpValue_congr {P Q : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (hQ : Q ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (h : P = Q) {c d : S → ℝ}
    (hc : c = d) : mrpValue P hP hγ0 hγ1 c = mrpValue Q hQ hγ0 hγ1 d := by
  subst h; subst hc; rfl

/-- **For finitely many players and states, finite action sets, stochastic transitions and
$0 \le \gamma < 1$, the value of a deviation of player $i$ is its value in the decision problem of
player $i$.** Let $I$ be a finite set of players and $S$ a finite set of states, let each player $i$
have a finite set $A_i$ of actions, and let $G$ be a stochastic game with rewards $r_i(s, a)$ and
stochastic transition probabilities $P(s, a, s')$ of joint actions $a = (a_j)_{j \in I}$. Let
$0 \le \gamma < 1$, let $x$ be a stationary profile, $i$ a player and $y$ a stationary randomized
policy of player $i$. Then the value of player $i$ when it follows $y$ and the others follow $x$ is
the value of $y$ in the decision problem $M_i(x)$.

Source: in substance, A. M. Fink, *Equilibrium in a stochastic n-person game*, Journal of Science of
the Hiroshima University, Series A-I 28 (1964), and M. Takahashi, *Equilibrium points of stochastic
non-cooperative n-person games*, Journal of Science of the Hiroshima University, Series A-I 28
(1964). -/
theorem value_update (G : StochasticGame ι S A) (hG : G.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (x : Profile S A) (i : ι) (y : StochasticPolicy S (A i)) :
    G.value hG hγ0 hγ1 (Function.update x i y) i =
      stochValue (G.deviationMDP x i) γ (deviationMDP_stochastic hG x i) hγ0 hγ1 y := by
  refine mrpValue_congr (policyKernel_mem (toMDP_stochastic hG i) _)
    (policyKernel_mem (deviationMDP_stochastic hG x i) _) hγ0 hγ1 ?_ ?_
  · funext s s'
    simp only [policyKernel, toMDP, deviationMDP, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul_deviationWeight x i y s a, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  · funext s
    simp only [policyReward, toMDP, deviationMDP, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul_deviationWeight x i y s a, sum_mul]
    exact sum_congr rfl fun b _ => by ring

/-- **For finitely many players and states, finite action sets, stochastic transitions and
$0 \le \gamma < 1$, the value of player $i$ is the value of its own policy in its decision
problem.** Let $I$ be a finite set of players and $S$ a finite set of states, let each player $i$
have a finite set $A_i$ of actions, and let $G$ be a stochastic game with rewards $r_i(s, a)$ and
stochastic transition probabilities $P(s, a, s')$ of joint actions $a = (a_j)_{j \in I}$. Let
$0 \le \gamma < 1$, let $x$ be a stationary profile and $i$ a player. Then the value of player $i$
under $x$ is the value of $x_i$ in the decision problem $M_i(x)$.

Source: derived here. -/
theorem value_eq_stochValue (G : StochasticGame ι S A) (hG : G.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (x : Profile S A) (i : ι) :
    G.value hG hγ0 hγ1 x i =
      stochValue (G.deviationMDP x i) γ (deviationMDP_stochastic hG x i) hγ0 hγ1 (x i) := by
  rw [← value_update, Function.update_eq_self]

/-- **For a finite set of players and states, finite nonempty action sets, stochastic transitions
and $0 \le \gamma < 1$, a stationary profile is a stationary Nash equilibrium, where a deviation is
another stationary randomized policy, exactly when each player's value is the optimal value of its
decision problem.** Let $I$ be a finite set of players and $S$ a finite set of states, let each
player $i$ have a finite set $A_i$ of actions, and let $G$ be a stochastic game with rewards
$r_i(s, a)$ and stochastic transition probabilities $P(s, a, s')$ of joint actions
$a = (a_j)_{j \in I}$. Assume that every $A_i$ is nonempty, and let $0 \le \gamma < 1$. Then a
stationary profile $x$ is a stationary Nash equilibrium if and only if, for every player $i$, the
value of player $i$ under $x$ is the optimal value of the decision problem $M_i(x)$.

Source: in substance, A. M. Fink, *Equilibrium in a stochastic n-person game*, Journal of Science of
the Hiroshima University, Series A-I 28 (1964), and M. Takahashi, *Equilibrium points of stochastic
non-cooperative n-person games*, Journal of Science of the Hiroshima University, Series A-I 28
(1964). -/
theorem isStationaryNash_iff [∀ i, Nonempty (A i)] (G : StochasticGame ι S A) (hG : G.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : Profile S A) :
    G.IsStationaryNash hG hγ0 hγ1 x ↔ ∀ i,
      G.value hG hγ0 hγ1 x i =
        optimalValue (G.deviationMDP x i) γ (deviationMDP_stochastic hG x i) hγ0 hγ1 := by
  constructor
  · intro h i
    set M := G.deviationMDP x i
    have hM := deviationMDP_stochastic hG x i
    refine le_antisymm ?_ fun s => ?_
    · rw [value_eq_stochValue]; exact stochValue_le_optimalValue hM hγ0 hγ1 _
    · have e : optimalValue M γ hM hγ0 hγ1 =
          G.value hG hγ0 hγ1 (Function.update x i (ofDet (greedy M γ
            (optimalValue M γ hM hγ0 hγ1)))) i := by
        rw [value_update, stochValue_ofDet hM hγ0 hγ1, policyValue_greedy hM hγ0 hγ1]
      rw [e]
      exact h i _ s
  · intro h i y s
    rw [value_update, h i]
    exact stochValue_le_optimalValue _ hγ0 hγ1 y s

end StochasticGame

end Cslib.Algorithms.Lean.MarkovDecision.StochasticGames
