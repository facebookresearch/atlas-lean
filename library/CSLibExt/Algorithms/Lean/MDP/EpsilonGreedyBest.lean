/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# The best policy to explore around

An agent that explores with probability $\varepsilon$ in every step uses the greedy policy of the
optimal values. Is that the best policy to explore around? Not always: the best one is optimal
in the process in which every action is replaced by a uniform action with probability
$\varepsilon$.

Let $M$ be a Markov decision process with finitely many states, a nonempty finite set $A$ of
actions, real rewards, stochastic transition probabilities and a discount $0 \le \gamma < 1$, and
let $0 \le \varepsilon \le 1$. The $\varepsilon$-greedy version of a deterministic stationary policy
$\pi$ takes the action $\pi(s)$ with probability $1 - \varepsilon$ and a uniform action with
probability $\varepsilon$, so the action $\pi(s)$ with probability
$1 - \varepsilon + \varepsilon/|A|$ in total. The explored process $M_\varepsilon$ has the reward
$(1 - \varepsilon) r(s, a) + \varepsilon \cdot \frac{1}{|A|} \sum_b r(s, b)$ and the transition
probabilities $(1 - \varepsilon) P(s, a, s') + \varepsilon \cdot \frac{1}{|A|} \sum_b P(s, b, s')$.
Best means: the largest value at every state at once, among the $\varepsilon$-greedy versions of
deterministic stationary policies.

* `uniformPolicy`: the uniform stochastic policy.
* `epsGreedy`: the $\varepsilon$-greedy version of a deterministic policy.
* `exploreMDP`, `exploreMDP_stochastic`: the explored process, which is stochastic.
* `stochValue_epsGreedy`: the value of the $\varepsilon$-greedy version of $\pi$ in $M$ is the value
  of $\pi$ in $M_\varepsilon$.
* `epsGreedy_optimal`: no $\varepsilon$-greedy version of a deterministic stationary policy has a
  value above the optimal value of $M_\varepsilon$ at any state, and the $\varepsilon$-greedy
  version of a greedy policy of $M_\varepsilon$ reaches it at every state.
* `cliffNext`, `cliff`, `cliff_stochastic`, `risky`, `safe`: the cliff and its two policies.
* `cliff_example`: in the cliff, the risky policy is optimal without exploration, while the
  difference of the values at the start of the $\varepsilon$-greedy versions of the risky and the
  safe policy is $(1 - \varepsilon)(1 - 5\varepsilon)/4$, so that the safe one is better for
  $1/5 < \varepsilon < 1$.

**Reading.** In the cliff, a start state leads to an edge (reward $0$) or by a long road to the goal
(reward $1/4$); the edge leads to the goal (reward $1$) or into the cliff (reward $-4$); the goal
and the cliff stay where they are with reward $0$, and $\gamma = 1/2$. Without exploration, going
along the edge is optimal, with the value $1/2$ at the start. With exploration $\varepsilon$, the
value at the start of the $\varepsilon$-greedy version of the edge policy minus that of the road is
$(1 - \varepsilon)(1 - 5\varepsilon)/4$: for $1/5 < \varepsilon < 1$ the safe road is better, and at
$\varepsilon = 1$ the two values are equal.

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd edition, MIT Press,
  2018, §5.4 and Example 6.6.
-/

@[expose] public section

open Finset Convexity

namespace Cslib.Algorithms.Lean.MarkovDecision.EpsilonGreedy

open Simplex Simplex.StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **Uniform stochastic policy.** For a finite set $S$ of states and a nonempty finite set $A$ of
actions, the stationary stochastic policy that takes every action with probability $1/|A|$ in every
state.

Source: introduced here as notation. -/
noncomputable abbrev uniformPolicy : StochasticPolicy S A := fun _ => StdSimplex.barycenter

/-- **$\varepsilon$-greedy version of a deterministic policy.** For $0 \le \varepsilon \le 1$ and a
deterministic stationary policy $\pi$ on finitely many states and a nonempty finite set $A$ of
actions, the stationary stochastic policy that takes in state $s$ the action $\pi(s)$ with
probability $1 - \varepsilon$ and a uniform action with probability $\varepsilon$; in total the
action $\pi(s)$ with probability $1 - \varepsilon + \varepsilon/|A|$ and every other action with
probability $\varepsilon/|A|$.

Source: the $\varepsilon$-greedy policies of R. S. Sutton and A. G. Barto, *Reinforcement Learning:
An Introduction*, 2nd edition, MIT Press, 2018, §5.4; written here with the mixture of stochastic
policies. -/
noncomputable def epsGreedy (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : S → A) :
    StochasticPolicy S A :=
  mix ε hε0 hε1 (ofDet π) uniformPolicy

/-- **The explored process.** For a Markov decision process $M$ with finitely many states, a
nonempty finite set $A$ of actions, rewards $r(s, a)$ and transition probabilities $P(s, a, s')$,
and a real number $\varepsilon$, the process with the same states and actions, the reward
$(1 - \varepsilon) r(s, a) + \varepsilon \cdot \frac{1}{|A|} \sum_b r(s, b)$ and the transition
probabilities $(1 - \varepsilon) P(s, a, s') + \varepsilon \cdot \frac{1}{|A|} \sum_b P(s, b, s')$:
every action is replaced by a uniform action with probability $\varepsilon$.

Source: in substance the environment of R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction*, 2nd edition, MIT Press, 2018, §5.4, in which the exploration is moved into the
process. -/
noncomputable def exploreMDP (M : MDP S A ℝ) (ε : ℝ) : MDP S A ℝ where
  reward s a := (1 - ε) * M.reward s a + ε * (∑ b, M.reward s b) / Fintype.card A
  prob s a s' := (1 - ε) * M.prob s a s' + ε * (∑ b, M.prob s b s') / Fintype.card A

omit [DecidableEq S] in
/-- **For $0 \le \varepsilon \le 1$, the explored process of a stochastic process is stochastic.**
For a Markov decision process with finitely many states, a nonempty finite set of actions and
transition probabilities that are nonnegative and sum to $1$, and for $0 \le \varepsilon \le 1$, the
transition probabilities of the explored process are nonnegative and sum to $1$.

Source: derived here. -/
theorem exploreMDP_stochastic {M : MDP S A ℝ} (hM : M.Stochastic) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : (exploreMDP M ε).Stochastic := by
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · have h1 := hM.1 s a s'
    have h2 : 0 ≤ ∑ b, M.prob s b s' := Finset.sum_nonneg fun b _ => hM.1 s b s'
    simp only [exploreMDP]
    have : 0 ≤ 1 - ε := by linarith
    positivity
  · simp only [exploreMDP, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun s' b => M.prob s b s')]
    simp only [hM.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring

omit [Fintype S] [DecidableEq S] in
private theorem epsGreedy_prob [DecidableEq A] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : S → A)
    (s : S) (a : A) :
    (epsGreedy ε hε0 hε1 π).prob s a =
      (1 - ε) * (if a = π s then 1 else 0) + ε * (Fintype.card A : ℝ)⁻¹ := by
  rw [epsGreedy, mix_prob, ofDet_prob]
  simp [uniformPolicy, prob, StdSimplex.weights_barycenter_apply]

-- The expected action value of the ε-greedy law is the action value of the explored process.
omit [DecidableEq S] in
private theorem sum_epsGreedy_qValue (M : MDP S A ℝ) (γ ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : S → A) (V : S → ℝ) (s : S) :
    ∑ a, (epsGreedy ε hε0 hε1 π).prob s a * qValue M γ V s a =
      qValue (exploreMDP M ε) γ V s (π s) := by
  classical
  simp only [epsGreedy_prob, qValue, exploreMDP, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := univ) (t := univ)]
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [Finset.mul_sum, Finset.sum_mul]
  ring_nf
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring


/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
stochastic transitions, $0 \le \gamma < 1$ and $0 \le \varepsilon \le 1$, the value of the
$\varepsilon$-greedy version of a deterministic stationary policy is the value of that policy in the
explored process.** Let $M$ be a Markov decision process with finitely many states, a nonempty
finite set $A$ of actions, real rewards and transition probabilities that are nonnegative and sum to
$1$, let $0 \le \gamma < 1$ and $0 \le \varepsilon \le 1$, and let $\pi$ be a deterministic
stationary policy. The value in $M$ with discount $\gamma$ of the policy that takes $\pi(s)$ with
probability $1 - \varepsilon$ and a uniform action with probability $\varepsilon$ equals the value
of $\pi$ with discount $\gamma$ in the process with the reward $(1 - \varepsilon) r(s, a) +
\varepsilon \cdot \frac{1}{|A|} \sum_b r(s, b)$ and the transition probabilities $(1 - \varepsilon)
P(s, a, s') + \varepsilon \cdot \frac{1}{|A|} \sum_b P(s, b, s')$.

Source: in substance R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd
edition, MIT Press, 2018, §5.4. -/
theorem stochValue_epsGreedy {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : S → A) :
    stochValue M γ hM hγ0 hγ1 (epsGreedy ε hε0 hε1 π) =
      policyValue (exploreMDP M ε) γ (exploreMDP_stochastic hM hε0 hε1) hγ0 hγ1 π := by
  refine (eq_stochValue hM hγ0 hγ1 _ fun s => ?_).symm
  rw [sum_epsGreedy_qValue]
  have h := congrFun (policyBellman_policyValue (exploreMDP_stochastic hM hε0 hε1) hγ0 hγ1 π) s
  exact h.symm

/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
stochastic transitions, $0 \le \gamma < 1$ and $0 \le \varepsilon \le 1$, the best
$\varepsilon$-greedy version of a deterministic stationary policy, at every state at once, is that
of a policy that is greedy for the optimal value of the explored process.** Let $M$ be a Markov
decision process with finitely many states, a nonempty finite set $A$ of actions, real rewards and
transition probabilities that are nonnegative and sum to $1$, let $0 \le \gamma < 1$ and $0 \le
\varepsilon \le 1$, and let $V_\varepsilon$ be the optimal value with discount $\gamma$ of the
process in which every action is replaced by a uniform action with probability $\varepsilon$. For
every deterministic stationary policy $\pi$, the value in $M$ of its $\varepsilon$-greedy version,
which takes $\pi(s)$ with probability $1 - \varepsilon$ and a uniform action with probability
$\varepsilon$, is at most $V_\varepsilon$ at every state; and the $\varepsilon$-greedy version of a
policy that is greedy for $V_\varepsilon$ in that process has the value $V_\varepsilon$.

Source: in substance R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd
edition, MIT Press, 2018, §5.4. -/
theorem epsGreedy_optimal {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∀ π : S → A, stochValue M γ hM hγ0 hγ1 (epsGreedy ε hε0 hε1 π) ≤
      optimalValue (exploreMDP M ε) γ (exploreMDP_stochastic hM hε0 hε1) hγ0 hγ1) ∧
    stochValue M γ hM hγ0 hγ1 (epsGreedy ε hε0 hε1 (greedy (exploreMDP M ε) γ
        (optimalValue (exploreMDP M ε) γ (exploreMDP_stochastic hM hε0 hε1) hγ0 hγ1))) =
      optimalValue (exploreMDP M ε) γ (exploreMDP_stochastic hM hε0 hε1) hγ0 hγ1 := by
  refine ⟨fun π => ?_, ?_⟩
  · rw [stochValue_epsGreedy]
    exact policyValue_le_optimalValue _ hγ0 hγ1 π
  · rw [stochValue_epsGreedy]
    exact policyValue_greedy _ hγ0 hγ1

/-! ### The cliff -/

/-- **Moves of the cliff.** On the states $0$ (start), $1$ (edge), $2$ (goal) and $3$ (cliff) and
the actions $0$ and $1$: from the start, the action $0$ leads to the edge and the action $1$ to the
goal; from the edge, the action $0$ leads to the goal and the action $1$ into the cliff; the goal
and the cliff stay where they are.

Source: introduced here as notation. -/
def cliffNext : Fin 4 → Fin 2 → Fin 4 := ![![1, 2], ![2, 3], ![2, 2], ![3, 3]]

/-- **The cliff.** The Markov decision process on the states $0$ (start), $1$ (edge), $2$ (goal) and
$3$ (cliff) with the actions $0$ and $1$ and deterministic moves: from the start, the action $0$
goes to the edge with reward $0$ and the action $1$ goes by a long road to the goal with reward
$1/4$; from the edge, the action $0$ goes to the goal with reward $1$ and the action $1$ goes into
the cliff with reward $-4$; the goal and the cliff stay where they are with reward $0$.

Source: in substance the cliff of R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction*, 2nd edition, MIT Press, 2018, Example 6.6; written here with 4 states. -/
noncomputable def cliff : MDP (Fin 4) (Fin 2) ℝ where
  reward := ![![0, 1 / 4], ![1, -4], ![0, 0], ![0, 0]]
  prob s a s' := if s' = cliffNext s a then 1 else 0

/-- **The cliff is stochastic.** Its transition probabilities are nonnegative and sum to $1$.

Source: derived here. -/
theorem cliff_stochastic : cliff.Stochastic :=
  ⟨fun s a s' => by simp only [cliff]; split_ifs <;> norm_num, fun s a => by simp [cliff]⟩

/-- **The risky policy of the cliff.** The deterministic policy that takes the action $0$ in every
state: from the start along the edge, and from the edge to the goal.

Source: introduced here as notation. -/
def risky : Fin 4 → Fin 2 := ![0, 0, 0, 0]

/-- **The safe policy of the cliff.** The deterministic policy that takes the action $1$ at the
start, the long road to the goal, and the action $0$ in the other states.

Source: introduced here as notation. -/
def safe : Fin 4 → Fin 2 := ![1, 0, 0, 0]


private theorem half_nonneg' : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num

-- The value of the risky policy without exploration.
private noncomputable def riskyValue : Fin 4 → ℝ := ![1 / 2, 1, 0, 0]

private theorem policyValue_risky :
    policyValue cliff (1 / 2) cliff_stochastic half_nonneg' half_lt_one' risky = riskyValue := by
  refine (eq_policyValue_of_policyBellman_eq _ _ _ _ ?_).symm
  funext s
  fin_cases s <;> simp [policyBellman, qValue, cliff, cliffNext, risky, riskyValue,
    Fin.sum_univ_succ]

private theorem optimalValue_cliff :
    optimalValue cliff (1 / 2) cliff_stochastic half_nonneg' half_lt_one' = riskyValue := by
  refine (eq_optimalValue_of_bellman_eq _ _ _ ?_).symm
  funext s
  have h2 : ∀ f : Fin 2 → ℝ, Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
    intro f
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a _ => by fin_cases a <;> simp
    · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))
  simp only [bellman, h2]
  fin_cases s <;> simp [qValue, cliff, cliffNext, riskyValue, Fin.sum_univ_succ] <;> norm_num

-- The values of the two ε-greedy versions in the explored cliff.
private noncomputable def riskyEps (ε : ℝ) : Fin 4 → ℝ :=
  ![ε / 8 + (1 - ε / 2) * (1 - 5 * ε / 2) / 2, 1 - 5 * ε / 2, 0, 0]

private noncomputable def safeEps (ε : ℝ) : Fin 4 → ℝ :=
  ![1 / 4 - ε / 8 + ε / 2 * (1 - 5 * ε / 2) / 2, 1 - 5 * ε / 2, 0, 0]

private theorem stochValue_risky {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    stochValue cliff (1 / 2) cliff_stochastic half_nonneg' half_lt_one'
      (epsGreedy ε hε0 hε1 risky) = riskyEps ε := by
  rw [stochValue_epsGreedy]
  refine (eq_policyValue_of_policyBellman_eq _ _ _ _ ?_).symm
  funext s
  fin_cases s <;>
    simp only [policyBellman, qValue, exploreMDP, cliff, Fin.sum_univ_succ] <;>
    norm_num [cliffNext, risky, riskyEps] <;> ring

private theorem stochValue_safe {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    stochValue cliff (1 / 2) cliff_stochastic half_nonneg' half_lt_one'
      (epsGreedy ε hε0 hε1 safe) = safeEps ε := by
  rw [stochValue_epsGreedy]
  refine (eq_policyValue_of_policyBellman_eq _ _ _ _ ?_).symm
  funext s
  fin_cases s <;>
    simp only [policyBellman, qValue, exploreMDP, cliff, Fin.sum_univ_succ] <;>
    norm_num [cliffNext, safe, safeEps] <;> ring

/-- **In the cliff with $\gamma = 1/2$ the risky policy is optimal without exploration, and for $1/5
< \varepsilon < 1$ its $\varepsilon$-greedy version has a smaller value at the start than that of
the safe policy.** In the cliff with discount $\gamma = 1/2$ (start, edge, goal, cliff; from the
start to the edge with reward $0$ or by a long road to the goal with reward $1/4$; from the edge to
the goal with reward $1$ or into the cliff with reward $-4$; goal and cliff absorbing with reward
$0$):

1. the risky policy, along the edge, has the optimal value;
2. the optimal value at the start is $1/2$;
3. for $0 \le \varepsilon \le 1$, the value at the start of the $\varepsilon$-greedy version of the
   risky policy minus that of the safe policy, the long road, is
   $(1 - \varepsilon)(1 - 5\varepsilon)/4$;
4. for $1/5 < \varepsilon < 1$, the $\varepsilon$-greedy version of the safe policy has the larger
   value at the start.

Source: in substance the phenomenon of R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction*, 2nd edition, MIT Press, 2018, Example 6.6. Derived here: this process and its values.
-/
theorem cliff_example :
    policyValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num) risky =
      optimalValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num) ∧
    optimalValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num) 0 = 1 / 2 ∧
    (∀ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
          (epsGreedy ε hε0 hε1 risky) 0 -
        stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
          (epsGreedy ε hε0 hε1 safe) 0 = (1 - ε) * (1 - 5 * ε) / 4) ∧
    ∀ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1), 1 / 5 < ε → ε < 1 →
      stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
          (epsGreedy ε hε0 hε1 risky) 0 <
        stochValue cliff (1 / 2) cliff_stochastic (by norm_num) (by norm_num)
          (epsGreedy ε hε0 hε1 safe) 0 := by
  have hdiff : ∀ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      stochValue cliff (1 / 2) cliff_stochastic half_nonneg' half_lt_one'
          (epsGreedy ε hε0 hε1 risky) 0 -
        stochValue cliff (1 / 2) cliff_stochastic half_nonneg' half_lt_one'
          (epsGreedy ε hε0 hε1 safe) 0 = (1 - ε) * (1 - 5 * ε) / 4 := by
    intro ε hε0 hε1
    rw [stochValue_risky, stochValue_safe]
    simp [riskyEps, safeEps]
    ring
  refine ⟨by rw [policyValue_risky, optimalValue_cliff], by rw [optimalValue_cliff]; rfl,
    hdiff, fun ε hε0 hε1 h1 h2 => ?_⟩
  have h := hdiff ε hε0 hε1
  have : (1 - ε) * (1 - 5 * ε) / 4 < 0 := by
    have ha : 0 < 1 - ε := by linarith
    have hb : 1 - 5 * ε < 0 := by linarith
    nlinarith
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.EpsilonGreedy
