/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Rewarding an agent for its own part of a team reward

Several agents work on one task and all get the reward of the team. Most of the reward of one agent
then depends on the others: for that agent it is noise. Can each agent be paid for its own part
without changing what is good for the team?

Finitely many agents $j$ have finite sets of actions, $G(a)$ is the team reward of the joint action
$a$, and agent $i$ has a default action $c_i$. Its own part is $D_i(a) = G(a) - G(a_{-i}, c_i)$, the
team reward minus the team reward with the action of agent $i$ replaced by $c_i$. When the agents
draw their actions independently, agent $j$ from $\pi_j$, agent $i$ learns with a score $s_i$ of
mean $0$ under $\pi_i$, such as $\nabla_\theta \log \pi_{i, \theta}$.

* `ownPart`: the own part $D_i$.
* `own_part_same_goals`: a change of action of one agent changes its own part by as much as the team
  reward, so $-G$ is an exact potential of the costs $-D_i$, the two games have the same pure Nash
  equilibria and a best joint action of the team is one of them; for independent mixed strategies
  with weights of sum $1$, a change of the mixed strategy of one agent changes its expected own part
  and the expected team reward by the same amount.
* `own_part_same_direction`: for independent actions, weights of sum $1$ for agent $i$ and a score
  of mean $0$, every function of the other agents' actions subtracted from $G$ keeps the mean of the
  estimate of agent $i$, in particular its own part.
* `own_part_removes_noise`: for independent actions with probability laws and a team reward that is
  a sum of one part per agent, the own part depends on the action of agent $i$ only, and for every
  constant baseline the mean square of the team estimate keeps $E|s_i|^2 \sum_{j \ne i} V_j$, with
  $V_j$ the variance of the part of agent $j$, while that of the own part depends on agent $i$
  alone.
* `selfish_reward_not_enough`: in a prisoner's dilemma with the payoffs $3$, $0$, $4$, $1$, the
  private rewards have mutual defection as their only pure Nash equilibrium, which is not best for
  the team, while the own parts make mutual cooperation an equilibrium.

**Reading.** An agent can be paid for the difference that it makes instead of the result of the
team, and the goals stay the same: a change of action changes its own part and the team reward
equally, so the pure Nash equilibria agree and a best joint action of the team is one of them; for
independent mixed strategies a change of the mixed strategy of one agent changes the two expected
rewards by the same amount, so the mixed equilibria agree as well (not formalized). For independent
actions and a score of mean $0$ the learning direction stays the same, since the subtracted term
does not depend on the action of the agent. When the team reward is a sum of one part per agent, the
noise of the others disappears from the own part, while with the team reward it stays for every
constant baseline. For $n \ge 1$ agents with fair coins, the number of heads as team reward and the
score $\pm 1/2$, the gradient of one agent is $1/4$, and the total variance of its estimate is
$n(n + 1)/16 - 1/16$ with the team reward, $(n - 1)/16$ with the team reward minus $n/2$, the best
constant baseline, $1/16$ with the own part for the default tails and $0$ with the own part minus
$1/2$. The ratio of this variance to the squared gradient is $n(n + 1) - 1$, $n - 1$, $1$ and $0$;
the number of independent samples for a given relative mean squared error is proportional to it (not
formalized), so it grows with the number of agents under the team reward. A selfish reward is not
enough: in the prisoner's dilemma the private rewards add up to the team reward, but an action also
changes the private reward of the other agent, and the only pure Nash equilibrium of the private
rewards is worse for the team than mutual cooperation. The price of the own part is one more
evaluation of the team reward per agent, with its default action.

Not claimed: that all equilibria are good, since the team game can have bad equilibria and the own
parts keep them; anything on interactions that do not add up beyond the first two results; how to
choose the default action.

## References

* D. Monderer and L. S. Shapley, "Potential games", Games Econom. Behav. 14 (1996), 124–143, Lemma
  2.1 and §2 (not read; unverified).
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, §8.9, p. 29 (not read;
  unverified).
* J. Foerster, G. Farquhar, T. Afouras, N. Nardelli and S. Whiteson, *Counterfactual multi-agent
  policy gradients*, AAAI (2018), 2974–2982 (not read; unverified).
* D. H. Wolpert and K. Tumer, *Optimal payoff functions for members of collectives*, Advances in
  Complex Systems 4 (2001), 265–279 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.OwnPartOfATeamReward

open Finset MathlibExt.GameTheory.PotentialGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The own part of an agent in a team reward.** Let finitely many agents $j$ have sets of actions
$A_j$, let $G(a)$ be a real team reward of the joint action $a = (a_j)_j$, and let $c_i$ be a
default action of agent $i$. The own part of agent $i$ is

$$D_i(a) = G(a) - G(a_{-i}, c_i),$$

where $(a_{-i}, c_i)$ is $a$ with the action of agent $i$ replaced by $c_i$: the difference that the
action of agent $i$ makes to the team reward, against its default action.

Source: introduced here. Background: D. H. Wolpert and K. Tumer, *Optimal payoff functions for
members of collectives*, Advances in Complex Systems 4 (2001), 265–279 (not read; unverified). -/
def ownPart (G : (∀ i, A i) → ℝ) (c : ∀ i, A i) (i : ι) (a : ∀ i, A i) : ℝ :=
  G a - G (Function.update a i (c i))

-- The weight of the actions of the agents other than `i`.
private noncomputable def restWeight (π : ∀ j, A j → ℝ) (i : ι) (a : ∀ j, A j) : ℝ :=
  ∏ j ∈ univ.erase i, π j (a j)

omit [∀ i, Fintype (A i)] in
-- The weight of the other agents does not depend on the action of agent `i`.
private theorem restWeight_update (π : ∀ j, A j → ℝ) (i : ι) (a : ∀ j, A j) (x : A i) :
    restWeight π i (Function.update a i x) = restWeight π i a :=
  Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [∀ i, Fintype (A i)] in
-- The product weight is the weight of agent `i` times the weight of the others.
private theorem prod_eq_mul_restWeight (π : ∀ j, A j → ℝ) (i : ι) (a : ∀ j, A j) :
    ∏ j, π j (a j) = π i (a i) * restWeight π i a :=
  (Finset.mul_prod_erase univ (fun j => π j (a j)) (mem_univ i)).symm

-- For a function that does not depend on the action of agent `i`, the sums over the profiles
-- with a given action of agent `i` do not depend on that action.
private theorem fiber_sum_eq [∀ i, DecidableEq (A i)] (i : ι) (F : (∀ j, A j) → ℝ)
    (hF : ∀ a (x : A i), F (Function.update a i x) = F a) (x y : A i) :
    ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x), F a =
      ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = y), F a := by
  refine Finset.sum_nbij' (fun a => Function.update a i y) (fun a => Function.update a i x)
    ?_ ?_ ?_ ?_ ?_
  · intro a _
    simp
  · intro a _
    simp
  · intro a ha
    have h : a i = x := (Finset.mem_filter.1 ha).2
    simp only [Function.update_idem]
    rw [← h, Function.update_eq_self]
  · intro a ha
    have h : a i = y := (Finset.mem_filter.1 ha).2
    simp only [Function.update_idem]
    rw [← h, Function.update_eq_self]
  · intro a _
    exact (hF a y).symm

-- Independence of agent `i` from the others: a function of the others' actions times a function
-- of the action of `i` has as mean a product, through the fiber sum at any action `x₀`.
private theorem sum_fiber_smul [∀ i, DecidableEq (A i)] {M : Type*} [AddCommGroup M] [Module ℝ M]
    (π : ∀ j, A j → ℝ)
    (i : ι) (F : (∀ j, A j) → ℝ) (hF : ∀ a (x : A i), F (Function.update a i x) = F a)
    (v : A i → M) (x₀ : A i) :
    ∑ a, ((∏ j, π j (a j)) * F a) • v (a i) =
      (∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x₀), restWeight π i a * F a) •
        ∑ x, π i x • v x := by
  set K := ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x₀), restWeight π i a * F a
  have hfib : ∑ a, ((∏ j, π j (a j)) * F a) • v (a i) =
      ∑ x, ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x),
        ((∏ j, π j (a j)) * F a) • v (a i) :=
    (Finset.sum_fiberwise_of_maps_to (fun a _ => mem_univ (a i)) _).symm
  rw [hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hK : ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x), restWeight π i a * F a = K :=
    fiber_sum_eq i _ (fun a z => by rw [restWeight_update, hF]) x x₀
  calc ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x), ((∏ j, π j (a j)) * F a) • v (a i)
      = ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x),
          (π i x * (restWeight π i a * F a)) • v x := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h : a i = x := (Finset.mem_filter.1 ha).2
        rw [prod_eq_mul_restWeight, h, mul_assoc]
    _ = (π i x * K) • v x := by rw [← Finset.sum_smul, ← Finset.mul_sum, hK]
    _ = K • π i x • v x := by rw [smul_smul, mul_comm]

-- The real case of `sum_fiber_smul`, with the mean of a function of the others' actions.
private theorem sum_fiber_mul [∀ i, DecidableEq (A i)] (π : ∀ j, A j → ℝ) (i : ι)
    (F : (∀ j, A j) → ℝ)
    (hF : ∀ a (x : A i), F (Function.update a i x) = F a) (x₀ : A i) :
    ∑ a, (∏ j, π j (a j)) * F a =
      (∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = x₀), restWeight π i a * F a) *
        ∑ x, π i x := by
  have h := sum_fiber_smul π i F hF (fun _ => (1 : ℝ)) x₀
  simp only [smul_eq_mul, mul_one] at h
  exact h

-- The mean of a function of the others' actions times a function of the action of `i`.
private theorem sum_split {M : Type*} [AddCommGroup M] [Module ℝ M] (π : ∀ j, A j → ℝ)
    (i : ι) (hπ : ∑ x, π i x = 1) (F : (∀ j, A j) → ℝ)
    (hF : ∀ a (x : A i), F (Function.update a i x) = F a) (v : A i → M) :
    ∑ a, ((∏ j, π j (a j)) * F a) • v (a i) =
      (∑ a, (∏ j, π j (a j)) * F a) • ∑ x, π i x • v x := by
  classical
  rcases isEmpty_or_nonempty (A i) with h | ⟨⟨x₀⟩⟩
  · have : IsEmpty (∀ j, A j) := ⟨fun a => h.false (a i)⟩
    simp [Finset.univ_eq_empty]
  · rw [sum_fiber_smul π i F hF v x₀, sum_fiber_mul π i F hF x₀, hπ, mul_one]

/-- **Paying every agent its own part keeps the goals of the team: a change of action of one agent
changes its own part by as much as the team reward, so the costs $-D_i$ have the exact potential
$-G$, the game of the own parts has the same pure Nash equilibria as the game in which every agent
gets $G$, a best joint action of the team is one of them, and, for independent mixed strategies with
weights of sum $1$, a change of the mixed strategy of one agent changes its expected own part and
the expected team reward by the same amount.** Let finitely many agents $j$ have finite sets of
actions $A_j$, let $G(a)$ be the team reward of a joint action $a = (a_j)_j$, and for an agent $i$
with a default action $c_i$ let $D_i(a) = G(a) - G(a_{-i}, c_i)$ be its own part, where
$(a_{-i}, x)$ is $a$ with the action of agent $i$ replaced by $x$. Then:

1. $D_i(a_{-i}, b) - D_i(a) = G(a_{-i}, b) - G(a)$ for every agent $i$, joint action $a$ and action
   $b$ of agent $i$;
2. $-G$ is an exact potential of the costs $-D_i$: every change of action of one agent changes the
   cost of that agent by the change of $-G$;
3. a joint action is a pure Nash equilibrium of the costs $-D_i$ exactly when it is one of the costs
   $-G$, the same for every agent;
4. a joint action $a$ with $G(b) \le G(a)$ for every $b$ is a pure Nash equilibrium of the costs
   $-D_i$;
5. if the agents draw their actions independently, agent $j$ with weights $\pi_j$, and $\nu$ are
   other weights for agent $i$, with $\sum_x \pi_i(x) = \sum_x \nu(x) = 1$, then replacing $\pi_i$
   by $\nu$ changes $E[D_i]$ by as much as $E[G]$, where $E$ is the sum against the weights
   $\prod_j \pi_j(a_j)$ of the joint actions.

Source: derived here, except that item 4 is a case of the fact that a minimiser of an exact
potential is a pure Nash equilibrium: D. Monderer and L. S. Shapley, "Potential games", Games
Econom. Behav. 14 (1996), 124–143, Lemma 2.1 (not read; unverified). Background for exact
potentials: D. Monderer and L. S. Shapley, "Potential games", Games Econom. Behav. 14 (1996),
124–143, §2 (not read; unverified). -/
theorem own_part_same_goals (G : (∀ i, A i) → ℝ) (c : ∀ i, A i) :
    (∀ i a (b : A i), ownPart G c i (Function.update a i b) - ownPart G c i a =
      G (Function.update a i b) - G a) ∧
    IsExactPotential (fun i a => -ownPart G c i a) (fun a => -G a) ∧
    (∀ a, IsPureNash (fun i a => -ownPart G c i a) a ↔ IsPureNash (fun _ a => -G a) a) ∧
    (∀ a, (∀ b, G b ≤ G a) → IsPureNash (fun i a => -ownPart G c i a) a) ∧
    (∀ (π : ∀ j, A j → ℝ) (i : ι) (ν : A i → ℝ), ∑ x, π i x = 1 → ∑ x, ν x = 1 →
      (∑ a, (∏ j, Function.update π i ν j (a j)) * ownPart G c i a) -
          ∑ a, (∏ j, π j (a j)) * ownPart G c i a =
        (∑ a, (∏ j, Function.update π i ν j (a j)) * G a) - ∑ a, (∏ j, π j (a j)) * G a) := by
  have h1 : ∀ i a (b : A i), ownPart G c i (Function.update a i b) - ownPart G c i a =
      G (Function.update a i b) - G a := by
    intro i a b
    simp only [ownPart, Function.update_idem]
    ring
  refine ⟨h1, fun a i b => by linarith [h1 i a b], fun a => ?_, fun a ha => ?_,
    fun π i ν hπ hν => ?_⟩
  · constructor
    · intro h i b
      have := h i b
      linarith [h1 i a b]
    · intro h i b
      have := h i b
      linarith [h1 i a b]
  · exact (IsExactPotential.isPureNash_of_forall_le (Φ := fun a => -G a)
      (fun a i b => by linarith [h1 i a b]) fun t => by linarith [ha t])
  · -- the mean of `G` with the action of `i` set to `c i` does not depend on the policy of `i`
    set F : (∀ j, A j) → ℝ := fun a => G (Function.update a i (c i)) with hF
    have hFi : ∀ a (x : A i), F (Function.update a i x) = F a := fun a x => by
      simp only [hF, Function.update_idem]
    have hD : ∀ (w : (∀ j, A j) → ℝ), ∑ a, w a * ownPart G c i a =
        ∑ a, w a * G a - ∑ a, w a * F a := fun w => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp only [ownPart, hF]; ring
    have hmean : ∑ a, (∏ j, Function.update π i ν j (a j)) * F a =
        ∑ a, (∏ j, π j (a j)) * F a := by
      classical
      rcases isEmpty_or_nonempty (A i) with h | ⟨⟨x₀⟩⟩
      · have : IsEmpty (∀ j, A j) := ⟨fun a => h.false (a i)⟩
        simp [Finset.univ_eq_empty]
      · rw [sum_fiber_mul _ i F hFi x₀, sum_fiber_mul π i F hFi x₀]
        simp only [Function.update_self, hν, hπ, mul_one]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        exact Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hD, hD, hmean]
    ring

/-- **For agents that draw their actions independently, with weights of sum $1$ for agent $i$ and a
score $s_i$ of mean $0$ under them, subtracting from the team reward any function $b$ of the actions
of the other agents keeps the mean of the estimate $(G - b)\, s_i$ of agent $i$; in particular
paying agent $i$ its own part keeps its learning direction $E[G\, s_i]$.** Let finitely many agents
$j$ have finite sets of actions $A_j$, let $G(a)$ be the team reward of a joint action
$a = (a_j)_j$, and for an agent $i$ with a default action $c_i$ let $D_i(a) = G(a) - G(a_{-i}, c_i)$
be its own part, where $(a_{-i}, x)$ is $a$ with the action of agent $i$ replaced by $x$. The agents
draw their actions independently: agent $j$ draws $a_j$ with weights $\pi_j(a_j)$, so a joint action
has the weight $\prod_j \pi_j(a_j)$ and $E$ is the sum against these weights. Let $s_i(x)$ be
vectors of a real inner product space, such as $\nabla_\theta \log \pi_{i, \theta}(x)$, with
$\sum_x \pi_i(x) = 1$ and $\sum_x \pi_i(x)\, s_i(x) = 0$. Then:

1. $E[(G(a) - b(a))\, s_i(a_i)] = E[G(a)\, s_i(a_i)]$ for every real function $b$ of the joint
   action that does not depend on the action of agent $i$;
2. $E[D_i(a)\, s_i(a_i)] = E[G(a)\, s_i(a_i)]$ for every default action $c_i$.

Source: derived here, except that for real scores and a probability law $\pi_i$, for every choice of
the actions of the other agents, items 1 and 2 are cases of the fact that a fixed multiple of a
control of known mean keeps the mean: Art B. Owen, *Monte Carlo Theory, Methods and Examples*,
chapter 8, §8.9, p. 29 (not read; unverified). -/
theorem own_part_same_direction (G : (∀ i, A i) → ℝ) (π : ∀ j, A j → ℝ) (i : ι)
    (s : A i → E) (hπ : ∑ x, π i x = 1) (hs : ∑ x, π i x • s x = 0)
    (b : (∀ j, A j) → ℝ) (hb : ∀ a (x : A i), b (Function.update a i x) = b a) :
    ∑ a, (∏ j, π j (a j)) • ((G a - b a) • s (a i)) =
      ∑ a, (∏ j, π j (a j)) • (G a • s (a i)) ∧
    ∀ c : ∀ j, A j, ∑ a, (∏ j, π j (a j)) • (ownPart G c i a • s (a i)) =
      ∑ a, (∏ j, π j (a j)) • (G a • s (a i)) := by
  have hzero : ∀ b : (∀ j, A j) → ℝ, (∀ a (x : A i), b (Function.update a i x) = b a) →
      ∑ a, (∏ j, π j (a j)) • (b a • s (a i)) = 0 := by
    intro b hb
    simp only [smul_smul]
    rw [sum_split π i hπ b hb s, hs, smul_zero]
  have hdiff : ∀ b : (∀ j, A j) → ℝ, (∀ a (x : A i), b (Function.update a i x) = b a) →
      ∑ a, (∏ j, π j (a j)) • ((G a - b a) • s (a i)) =
        ∑ a, (∏ j, π j (a j)) • (G a • s (a i)) := by
    intro b hb
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, hzero b hb, sub_zero]
  refine ⟨hdiff b hb, fun c => ?_⟩
  exact hdiff (fun a => G (Function.update a i (c i)))
    (fun a x => by simp only [Function.update_idem])

-- The product weights of independent probability laws sum to `1`.
private theorem sum_prod_weight (π : ∀ j, A j → ℝ) (hπ : ∀ j, ∑ x, π j x = 1) :
    ∑ a : (∀ j, A j), ∏ j, π j (a j) = 1 := by
  have h := (Finset.prod_univ_sum (fun j => (univ : Finset (A j))) π).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp [hπ]

-- The mean of a function of the action of one agent `k`.
private theorem mean_single (π : ∀ j, A j → ℝ) (hπ : ∀ j, ∑ x, π j x = 1) (k : ι)
    (φ : A k → ℝ) : ∑ a : (∀ j, A j), (∏ j, π j (a j)) * φ (a k) = ∑ x, π k x * φ x := by
  have h := sum_split π k (hπ k) (fun _ => (1 : ℝ)) (fun _ _ => rfl) φ
  simp only [mul_one, smul_eq_mul, sum_prod_weight π hπ, one_mul] at h
  exact h

-- The mean of a product of functions of the actions of two different agents.
private theorem mean_pair (π : ∀ j, A j → ℝ) (hπ : ∀ j, ∑ x, π j x = 1) {k l : ι}
    (hkl : k ≠ l) (φ : A k → ℝ) (ψ : A l → ℝ) :
    ∑ a : (∀ j, A j), (∏ j, π j (a j)) * (φ (a k) * ψ (a l)) =
      (∑ x, π k x * φ x) * ∑ y, π l y * ψ y := by
  have h := sum_split π k (hπ k) (fun a => ψ (a l))
    (fun a x => by rw [Function.update_of_ne hkl.symm]) φ
  simp only [smul_eq_mul, mean_single π hπ l ψ] at h
  rw [mul_comm (∑ x, π k x * φ x), ← h]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **For agents that draw their actions independently from probability laws $\pi_j$ and a team
reward that is a sum $G(a) = \sum_j g_j(a_j)$ of one part per agent: the own part of agent $i$
depends only on its own action; for every constant baseline $\beta$, the mean square of the team
estimate $(G - \beta)\, s_i$ is the mean square of $(g_i + \mu - \beta)\, s_i$ plus
$E|s_i|^2 \sum_{j \ne i} V_j$, where $\mu = \sum_{j \ne i} E g_j$ and $V_j$ is the variance of $g_j$
under $\pi_j$, while the mean square of the estimate $(D_i - \beta)\, s_i$ of the own part depends
on agent $i$ alone; so when $E|s_i|^2 > 0$ and $V_j > 0$ for some $j \ne i$, the noise of the others
stays for every constant baseline.** Let finitely many agents $j$ have finite sets of actions $A_j$,
let $G(a)$ be the team reward of a joint action $a = (a_j)_j$, and for an agent $i$ with a default
action $c_i$ let $D_i(a) = G(a) - G(a_{-i}, c_i)$ be its own part, where $(a_{-i}, x)$ is $a$ with
the action of agent $i$ replaced by $x$. The agents draw their actions independently: agent $j$
draws $a_j$ with weights $\pi_j(a_j)$, so a joint action has the weight $\prod_j \pi_j(a_j)$ and $E$
is the sum against these weights. Assume $\sum_x \pi_j(x) = 1$ for every $j$ and
$G(a) = \sum_j g_j(a_j)$, let $m_j = \sum_x \pi_j(x)\, g_j(x)$,
$V_j = \sum_x \pi_j(x)\, (g_j(x) - m_j)^2$, $\mu = \sum_{j \ne i} m_j$, and let $s_i(x)$ be vectors
of a real inner product space. Then, for every real $\beta$:

1. $D_i(a) = g_i(a_i) - g_i(c_i)$ for every joint action $a$;
2. $E[G(a)\, s_i(a_i)] = \sum_x \pi_i(x)\, (g_i(x) + \mu)\, s_i(x)$;
3. the mean square $E|(G(a) - \beta)\, s_i(a_i)|^2$ is
   $\sum_x \pi_i(x)\, |(g_i(x) + \mu - \beta)\, s_i(x)|^2$ plus
   $\bigl(\sum_x \pi_i(x)\, |s_i(x)|^2\bigr) \sum_{j \ne i} V_j$;
4. $E|(D_i(a) - \beta)\, s_i(a_i)|^2 = \sum_x \pi_i(x)\, |(g_i(x) - g_i(c_i) - \beta)\, s_i(x)|^2$;
5. if $\pi_i \ge 0$, then
   $E|(G(a) - \beta)\, s_i(a_i)|^2 \ge \bigl(\sum_x \pi_i(x)\, |s_i(x)|^2\bigr) \sum_{j \ne i} V_j$.

Source: derived here. Background: J. Foerster, G. Farquhar, T. Afouras, N. Nardelli and S. Whiteson,
*Counterfactual multi-agent policy gradients*, AAAI (2018), 2974–2982 (not read; unverified). -/
theorem own_part_removes_noise (π : ∀ j, A j → ℝ) (hπ : ∀ j, ∑ x, π j x = 1)
    (g : ∀ j, A j → ℝ) (c : ∀ j, A j) (i : ι) (s : A i → E) (β : ℝ) :
    let G : (∀ j, A j) → ℝ := fun a => ∑ j, g j (a j)
    let m : ι → ℝ := fun j => ∑ x, π j x * g j x
    let V : ι → ℝ := fun j => ∑ x, π j x * (g j x - m j) ^ 2
    (∀ a, ownPart G c i a = g i (a i) - g i (c i)) ∧
    ∑ a, (∏ j, π j (a j)) • (G a • s (a i)) =
      ∑ x, π i x • ((g i x + ∑ j ∈ univ.erase i, m j) • s x) ∧
    ∑ a, (∏ j, π j (a j)) * ‖(G a - β) • s (a i)‖ ^ 2 =
      ∑ x, π i x * ‖(g i x + ∑ j ∈ univ.erase i, m j - β) • s x‖ ^ 2 +
        (∑ x, π i x * ‖s x‖ ^ 2) * ∑ j ∈ univ.erase i, V j ∧
    ∑ a, (∏ j, π j (a j)) * ‖(ownPart G c i a - β) • s (a i)‖ ^ 2 =
      ∑ x, π i x * ‖(g i x - g i (c i) - β) • s x‖ ^ 2 ∧
    ((∀ x, 0 ≤ π i x) → (∑ x, π i x * ‖s x‖ ^ 2) * ∑ j ∈ univ.erase i, V j ≤
      ∑ a, (∏ j, π j (a j)) * ‖(G a - β) • s (a i)‖ ^ 2) := by
  intro G m V
  set S := univ.erase i with hS
  set μ := ∑ j ∈ S, m j with hμ
  have hnorm : ∀ (t : ℝ) (v : E), ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := fun t v => by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsplitG : ∀ a : (∀ j, A j), G a = g i (a i) + ∑ j ∈ S, g j (a j) :=
    fun a => (Finset.add_sum_erase univ (fun j => g j (a j)) (mem_univ i)).symm
  -- the own part depends on the action of `i` only
  have hown : ∀ a, ownPart G c i a = g i (a i) - g i (c i) := by
    intro a
    simp only [ownPart, hsplitG, Function.update_self]
    have : ∑ j ∈ S, g j (Function.update a i (c i) j) = ∑ j ∈ S, g j (a j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    ring
  -- the noise of the others, `R`, has mean `0` and mean square `Σ V j`
  set R : (∀ j, A j) → ℝ := fun a => ∑ j ∈ S, (g j (a j) - m j) with hR
  have hRi : ∀ a (x : A i), R (Function.update a i x) = R a := fun a x =>
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hcent : ∀ j, ∑ x, π j x * (g j x - m j) = 0 := fun j => by
    have hm : m j = ∑ x, π j x * g j x := rfl
    rw [Finset.sum_congr rfl fun x _ => mul_sub (π j x) (g j x) (m j), Finset.sum_sub_distrib,
      ← Finset.sum_mul, hπ j, one_mul, hm, sub_self]
  have hR0 : ∑ a, (∏ j, π j (a j)) * R a = 0 := by
    simp only [hR, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by
      rw [mean_single π hπ j (fun x => g j x - m j), hcent j]
  have hR2 : ∑ a, (∏ j, π j (a j)) * R a ^ 2 = ∑ j ∈ S, V j := by
    have e : ∀ a : (∀ j, A j), (∏ j, π j (a j)) * R a ^ 2 =
        ∑ j ∈ S, ∑ k ∈ S, (∏ j, π j (a j)) * ((g j (a j) - m j) * (g k (a k) - m k)) := by
      intro a
      rw [hR, sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · change _ = ∑ x, π j x * (g j x - m j) ^ 2
      rw [← mean_single π hπ j (fun x => (g j x - m j) ^ 2)]
      exact Finset.sum_congr rfl fun a _ => by ring
    · intro k _ hkj
      have hp := mean_pair π hπ hkj (fun x => g k x - m k) (fun x => g j x - m j)
      beta_reduce at hp
      rw [show (∑ a : (∀ j, A j), (∏ j, π j (a j)) * ((g j (a j) - m j) * (g k (a k) - m k))) =
          ∑ a : (∀ j, A j), (∏ j, π j (a j)) * ((g k (a k) - m k) * (g j (a j) - m j)) from
        Finset.sum_congr rfl fun a _ => by ring, hp, hcent k, zero_mul]
    · intro h
      exact absurd ‹j ∈ S› h
  have hGR : ∀ a, G a = (g i (a i) + μ) + R a := fun a => by
    rw [hsplitG]
    simp only [hR, Finset.sum_sub_distrib, hμ]
    ring
  -- the mean of the team estimate
  have hgrad : ∑ a, (∏ j, π j (a j)) • (G a • s (a i)) = ∑ x, π i x • ((g i x + μ) • s x) := by
    have e : ∀ a : (∀ j, A j), (∏ j, π j (a j)) • (G a • s (a i)) =
        ((∏ j, π j (a j)) * 1) • ((g i (a i) + μ) • s (a i)) +
          ((∏ j, π j (a j)) * R a) • s (a i) := by
      intro a
      rw [hGR, add_smul, smul_add, mul_one, smul_smul, smul_smul]
    have h1 := sum_split π i (hπ i) (fun _ => (1 : ℝ)) (fun _ _ => rfl)
      (fun x => (g i x + μ) • s x)
    have h2 := sum_split π i (hπ i) R hRi s
    beta_reduce at h1 h2
    simp only [e, Finset.sum_add_distrib]
    rw [h1, h2, hR0, zero_smul, add_zero]
    simp only [mul_one, sum_prod_weight π hπ, one_smul]
  -- the mean square of the team estimate
  have hteam : ∑ a, (∏ j, π j (a j)) * ‖(G a - β) • s (a i)‖ ^ 2 =
      ∑ x, π i x * ‖(g i x + μ - β) • s x‖ ^ 2 + (∑ x, π i x * ‖s x‖ ^ 2) * ∑ j ∈ S, V j := by
    have e : ∀ a : (∀ j, A j), (∏ j, π j (a j)) * ‖(G a - β) • s (a i)‖ ^ 2 =
        (∏ j, π j (a j)) * ((g i (a i) + μ - β) ^ 2 * ‖s (a i)‖ ^ 2) +
          ((∏ j, π j (a j)) * R a) • (2 * (g i (a i) + μ - β) * ‖s (a i)‖ ^ 2) +
          ((∏ j, π j (a j)) * R a ^ 2) • ‖s (a i)‖ ^ 2 := by
      intro a
      have hG : G a - β = (g i (a i) + μ - β) + R a := by
        rw [hsplitG]
        simp only [hR, Finset.sum_sub_distrib, hμ]
        ring
      rw [hnorm, hG, smul_eq_mul, smul_eq_mul]
      ring
    simp only [e, Finset.sum_add_distrib]
    have h1 := mean_single π hπ i (fun x => (g i x + μ - β) ^ 2 * ‖s x‖ ^ 2)
    have h2 := sum_split π i (hπ i) R hRi (fun x => 2 * (g i x + μ - β) * ‖s x‖ ^ 2)
    have h3 := sum_split π i (hπ i) (fun a => R a ^ 2) (fun a x => by rw [hRi])
      (fun x => ‖s x‖ ^ 2)
    beta_reduce at h1 h2 h3
    rw [h1, h2, hR0, zero_smul, add_zero, h3, hR2, smul_eq_mul, mul_comm (∑ j ∈ S, V j)]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hnorm]
  refine ⟨hown, hgrad, hteam, ?_, fun hπ0 => ?_⟩
  · rw [← mean_single π hπ i (fun x => ‖(g i x - g i (c i) - β) • s x‖ ^ 2)]
    exact Finset.sum_congr rfl fun a _ => by rw [hown]
  · rw [hteam]
    have : 0 ≤ ∑ x, π i x * ‖(g i x + μ - β) • s x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (sq_nonneg _)
    linarith

/-- **In a prisoner's dilemma with the payoffs $3$, $0$, $4$, $1$ and the team reward equal to the
sum of the two private rewards, mutual defection is the only pure Nash equilibrium of the private
rewards and gives the team $2$ instead of $6$, while with the own parts for the default action to
defect, mutual cooperation, the best joint action of the team, is a pure Nash equilibrium and mutual
defection is not.** Two agents each cooperate or defect. The private reward of an agent is $3$ when
both cooperate, $0$ when it cooperates and the other defects, $4$ when it defects and the other
cooperates, and $1$ when both defect, and the team reward $G$ is the sum of the two private rewards.
With the costs equal to minus the rewards:

1. mutual defection is a pure Nash equilibrium of the private rewards;
2. it is the only one;
3. $G$ is $2$ at mutual defection and $6$ at mutual cooperation;
4. mutual cooperation maximizes $G$;
5. with the own parts $D_i$ for the default action to defect, mutual cooperation is a pure Nash
   equilibrium;
6. mutual defection is not.

Source: derived here. -/
theorem selfish_reward_not_enough :
    let r : Fin 2 → (Fin 2 → Bool) → ℝ := fun i a =>
      if a i then (if a (1 - i) then 3 else 0) else (if a (1 - i) then 4 else 1)
    let G : (Fin 2 → Bool) → ℝ := fun a => r 0 a + r 1 a
    IsPureNash (fun i a => -r i a) (fun _ => false) ∧
    (∀ a, IsPureNash (fun i a => -r i a) a → a = fun _ => false) ∧
    G (fun _ => false) < G (fun _ => true) ∧
    (∀ a, G a ≤ G (fun _ => true)) ∧
    IsPureNash (fun i a => -ownPart G (fun _ => false) i a) (fun _ => true) ∧
    ¬ IsPureNash (fun i a => -ownPart G (fun _ => false) i a) (fun _ => false) := by
  intro r G
  have hr : ∀ (p q : Bool),
      r 0 ![p, q] = (if p then (if q then 3 else 0) else (if q then 4 else 1)) ∧
      r 1 ![p, q] = (if q then (if p then 3 else 0) else (if p then 4 else 1)) := by
    intro p q
    simp [r]
  have hvec : ∀ a : Fin 2 → Bool, a = ![a 0, a 1] := fun a => by
    funext j
    fin_cases j <;> rfl
  have hu0 : ∀ (p q x : Bool), Function.update ![p, q] 0 x = ![x, q] := fun p q x => by
    funext j
    fin_cases j <;> simp
  have hu1 : ∀ (p q x : Bool), Function.update ![p, q] 1 x = ![p, x] := fun p q x => by
    funext j
    fin_cases j <;> simp
  have hc : (fun _ : Fin 2 => false) = ![false, false] := hvec _
  have hc' : (fun _ : Fin 2 => true) = ![true, true] := hvec _
  have hG : ∀ p q : Bool, G ![p, q] = r 0 ![p, q] + r 1 ![p, q] := fun _ _ => rfl
  have hnash : ∀ (cost : Fin 2 → (Fin 2 → Bool) → ℝ) (p q : Bool),
      IsPureNash cost ![p, q] ↔ (∀ x, cost 0 ![p, q] ≤ cost 0 ![x, q]) ∧
        (∀ x, cost 1 ![p, q] ≤ cost 1 ![p, x]) := by
    intro cost p q
    simp only [IsPureNash, Fin.forall_fin_two, hu0, hu1]
  have hown : ∀ (i : Fin 2) (a : Fin 2 → Bool),
      ownPart G (fun _ => false) i a = G a - G (Function.update a i false) := fun _ _ => rfl
  refine ⟨?_, fun a ha => ?_, ?_, fun a => ?_, ?_, ?_⟩
  · rw [hc, hnash]
    constructor <;> intro x <;> cases x <;> simp [hr]
  · rw [hvec a] at ha ⊢
    rw [hnash] at ha
    obtain ⟨h0, h1⟩ := ha
    have e0 := h0 false
    have e1 := h1 false
    rw [hc]
    revert e0 e1
    cases a 0 <;> cases a 1 <;> simp only [hr] <;> norm_num
  · rw [hc, hc', hG, hG]
    simp [hr]
    norm_num
  · rw [hvec a, hc', hG, hG]
    cases a 0 <;> cases a 1 <;> simp [hr] <;> norm_num
  · rw [hc', hnash]
    constructor <;> intro x <;> cases x <;>
      simp only [hown, hu0, hu1, hG, hr, neg_le_neg_iff] <;> norm_num
  · rw [hc, hnash]
    intro h
    have := h.1 true
    beta_reduce at this
    simp [ownPart, hu0, hG, hr] at this
    norm_num at this

end Cslib.MachineLearning.OwnPartOfATeamReward
