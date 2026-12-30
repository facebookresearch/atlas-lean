/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Return-conditioned imitation

A policy is learned from trajectories of a behaviour policy `b` by supervised learning of the action
given the state and the return obtained afterwards; at test time it is asked for a target return.
The conditioned policy models exact conditional action probabilities: in a state `s` with `h + 1`
steps left and target `z` of positive probability, it takes the action `a` with the probability of
`a` given that the return under `b` is `z` (`condPolicy`). At targets of probability `0` it follows
`b` by convention. It lowers its target by each reward received. The world is a Markov decision
process with finitely many states and actions (`MDP`), rewards `r(s, a)` and transition
probabilities `P(s, a, s')`; `returnProb` is the law of the return under `b`, and `condReturnProb`
and `condValue` are the law and the mean of the return of the conditioned policy. The optimal value
with `h` steps left is `finiteHorizonValue M 1 h`. Probability interpretations assume that the
transition and behaviour weights are probability laws; for arbitrary real weights the recursions
define weights and values.

* `condReturnProb_of_deterministic` (for deterministic transitions, any behaviour `b`): every return
  of nonzero probability under `b` is at most the optimal value; for a target `z` of nonzero
  probability under `b` (positive probability when `b` is a law), the conditioned policy gets
  exactly the return `z` with probability `1`; and if the optimal target `V_H(s)` has nonzero weight
  under `b`, every action of nonzero conditioned weight is optimal and the condition holds again at
  the next state. So if `b` reaches the optimal return with positive probability, the conditioned
  policy gets it with probability `1`: it is optimal from `s`.
* `condPolicy_riskyWorld` (for `0 < ε < 1/2` and a behaviour law that uses the risky action): in a
  world with one random step, the best policy takes a sure action and gets `1/2`, while the policy
  conditioned on the largest return `1` always takes a risky action, gets the return `1` with
  probability `ε` and `0` otherwise, `ε` on average, although its target `1` has positive
  probability under `b`. The loss is close to the whole best value when `ε` is small.

A target of positive probability under the behaviour is attained with probability `1` in a
deterministic world, but need not be in a random one.

## Proof outline

* **Deterministic worlds.** A return of nonzero probability is a sum of rewards along some actions,
  so it is at most the optimal value, by induction on the number of steps. For a target of nonzero
  weight under the behaviour, an action of nonzero conditioned weight leads to a state where the
  lowered target `z - r(s, a)` still has nonzero weight; by induction the conditioned return weights
  there are concentrated at that target, and the conditioned action weights add up to `1`. If the
  target `V_{h+1}(s)` has nonzero weight, then for every action of nonzero conditioned weight the
  lowered target is at most `V_h(s·a)`, and `r(s, a) + V_h(s·a) ≤ V_{h+1}(s)`, so there is equality.
* **The random world** is computed: the return `1` is reached only through the risky action and
  the lucky transition.

## References

* D. Brandfonbrener, A. Bietti, J. Buckman, R. Laroche and J. Bruna, *When does return-conditioned
  supervised learning work for offline reinforcement learning?*, NeurIPS 2022 (not read;
  unverified): return-conditioned supervised learning is optimal for deterministic transitions when
  the optimal return has positive probability under the behaviour, and can fail for random
  transitions.
-/

@[expose] public section

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

namespace Cslib.MachineLearning.ReturnConditioning

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Definitions -/

/-- **Return weights under a behaviour policy.** For finite state and action sets let $r(s,a)$ be
rewards, $P(s,a,s')$ real transition weights and $b_h(a\mid s)$ real action weights with $h$ steps
left. Define $m_0(s,z)=1$ if $z=0$ and $0$ otherwise, and $m_{h+1}(s,z)=\sum_a b_{h+1}(a\mid
s)\sum_{s'}P(s,a,s')\,m_h(s',z-r(s,a))$. When $P$ and $b$ are probability laws, $m_h(s,z)$ is the
probability that the return of $h$ steps from $s$ under $b$ is $z$.

Source: the behaviour return probabilities occur in D. Brandfonbrener, A. Bietti, J. Buckman, R.
Laroche and J. Bruna, *When does return-conditioned supervised learning work for offline
reinforcement learning?*, NeurIPS 2022 (not read; unverified). The recursion here allows arbitrary
real weights. -/
noncomputable def returnProb (M : MDP S A ℝ) (b : ℕ → S → A → ℝ) : ℕ → S → ℝ → ℝ
  | 0, _, z => if z = 0 then 1 else 0
  | h + 1, s, z => ∑ a, b (h + 1) s a * ∑ s', M.prob s a s' * returnProb M b h s' (z - M.reward s a)

/-- **Action weights conditioned on a return.** For finite state and action sets let $r(s,a)$ be
rewards, $P(s,a,s')$ real transition weights and $b_h(a\mid s)$ real action weights with $h$ steps
left. Define the return weights by $m_0(s,z)=1$ if $z=0$ and $0$ otherwise, and $m_{h+1}(s,z)=\sum_a
b_{h+1}(a\mid s)\sum_{s'}P(s,a,s')\,m_h(s',z-r(s,a))$. With $h+1$ steps left in $s$ and target $z$,
the weight of $a$ is $$b_{h+1}(a\mid s)\sum_{s'}P(s,a,s')\,m_h(s',z-r(s,a))\big/m_{h+1}(s,z)$$ when
the denominator is nonzero, and $b_{h+1}(a\mid s)$ otherwise. When $P$ and $b$ are probability laws
and the denominator is positive, this is the conditional probability of $a$ given that the return is
$z$.

Source: the policy obtained in the limit of return-conditioned supervised learning, the probability
of an action given the state and the return, in D. Brandfonbrener, A. Bietti, J. Buckman, R. Laroche
and J. Bruna, *When does return-conditioned supervised learning work for offline reinforcement
learning?*, NeurIPS 2022 (not read; unverified); adapted: here with $b$ itself when the target has
probability $0$. -/
noncomputable def condPolicy (M : MDP S A ℝ) (b : ℕ → S → A → ℝ) (h : ℕ) (s : S) (z : ℝ)
    (a : A) : ℝ :=
  if returnProb M b (h + 1) s z = 0 then b (h + 1) s a else
    b (h + 1) s a * (∑ s', M.prob s a s' * returnProb M b h s' (z - M.reward s a)) /
      returnProb M b (h + 1) s z

/-- **Return weights of the policy conditioned on a target.** For finite state and action sets let
$r(s,a)$ be rewards, $P(s,a,s')$ real transition weights and $b_h(a\mid s)$ real action weights with
$h$ steps left. Define the behaviour return weights by $m_0(s,z)=1$ if $z=0$ and $0$ otherwise, and
$m_{h+1}(s,z)=\sum_a b_{h+1}(a\mid s)\sum_{s'}P(s,a,s')\,m_h(s',z-r(s,a))$. The conditioned policy
with $h + 1$ steps left, in $s$ and with the target $z$, takes $a$ with the weight $c_h(s, z, a) =
b_{h+1}(a \mid s) \sum_{s'} P(s, a, s')\, m_h(s', z - r(s, a)) / m_{h+1}(s, z)$, and $b_{h+1}(a \mid
s)$ when $m_{h+1}(s, z) = 0$; it lowers its target by each reward received. Its return weights are
given by $n_0(s,z,w)=1$ if $w=0$ and $0$ otherwise, and $n_{h+1}(s,z,w)=\sum_a
c_h(s,z,a)\sum_{s'}P(s,a,s')\,n_h(s',z-r(s,a),w-r(s,a))$. When $P$ and $b$ are probability laws,
$n_h(s,z,w)$ is the probability of obtaining return $w$ in $h$ steps with initial target $z$.

Source: introduced here. -/
noncomputable def condReturnProb (M : MDP S A ℝ) (b : ℕ → S → A → ℝ) : ℕ → S → ℝ → ℝ → ℝ
  | 0, _, _, w => if w = 0 then 1 else 0
  | h + 1, s, z, w => ∑ a, condPolicy M b h s z a *
      ∑ s', M.prob s a s' * condReturnProb M b h s' (z - M.reward s a) (w - M.reward s a)

/-- **Value of the policy conditioned on a target.** For finite state and action sets let $r(s,a)$
be rewards, $P(s,a,s')$ real transition weights and $b_h(a\mid s)$ real action weights with $h$
steps left. Define the behaviour return weights by $m_0(s,z)=1$ if $z=0$ and $0$ otherwise, and
$m_{h+1}(s,z)=\sum_a b_{h+1}(a\mid s)\sum_{s'}P(s,a,s')\,m_h(s',z-r(s,a))$. The conditioned policy
with $h + 1$ steps left, in $s$ and with the target $z$, takes $a$ with the weight $c_h(s, z, a) =
b_{h+1}(a \mid s) \sum_{s'} P(s, a, s')\, m_h(s', z - r(s, a)) / m_{h+1}(s, z)$, and $b_{h+1}(a \mid
s)$ when $m_{h+1}(s, z) = 0$; it lowers its target by each reward received. Its value is given by
$v_0(s,z)=0$ and $v_{h+1}(s,z)=\sum_a
c_h(s,z,a)\bigl(r(s,a)+\sum_{s'}P(s,a,s')\,v_h(s',z-r(s,a))\bigr)$. When $P$ and $b$ are probability
laws, $v_h(s,z)$ is the mean return over $h$ steps with initial target $z$.

Source: introduced here. -/
noncomputable def condValue (M : MDP S A ℝ) (b : ℕ → S → A → ℝ) : ℕ → S → ℝ → ℝ
  | 0, _, _ => 0
  | h + 1, s, z => ∑ a, condPolicy M b h s z a *
      (M.reward s a + ∑ s', M.prob s a s' * condValue M b h s' (z - M.reward s a))

/-! ### Deterministic worlds -/

-- The conditioned probabilities add up to `1` when the target has nonzero probability.
private theorem sum_condPolicy (M : MDP S A ℝ) (b : ℕ → S → A → ℝ) (h : ℕ) (s : S) (z : ℝ)
    (hz : returnProb M b (h + 1) s z ≠ 0) : ∑ a, condPolicy M b h s z a = 1 := by
  simp only [condPolicy, ite_eq_right hz]
  rw [← Finset.sum_div, div_eq_one_iff_eq hz, returnProb]

section Deterministic

variable [DecidableEq S] (M : MDP S A ℝ) (step : S → A → S)
  (hdet : ∀ s a s', M.prob s a s' = if s' = step s a then 1 else 0) (b : ℕ → S → A → ℝ)
include hdet

omit [Fintype A] in
-- In a deterministic world the mean over the next state is the value at `step s a`.
private theorem sum_prob_mul (s : S) (a : A) (F : S → ℝ) :
    ∑ s', M.prob s a s' * F s' = F (step s a) := by
  simp [hdet, Finset.sum_ite_eq']

-- The return law in a deterministic world.
private theorem returnProb_succ_det (h : ℕ) (s : S) (z : ℝ) :
    returnProb M b (h + 1) s z = ∑ a, b (h + 1) s a * returnProb M b h (step s a)
      (z - M.reward s a) := by
  simp only [returnProb, sum_prob_mul M step hdet]

-- The optimal value in a deterministic world.
private theorem finiteHorizonValue_succ_det [Nonempty A] (h : ℕ) (s : S) :
    finiteHorizonValue M 1 (h + 1) s =
      univ.sup' univ_nonempty fun a ↦ M.reward s a + finiteHorizonValue M 1 h (step s a) := by
  rw [finiteHorizonValue_succ]
  simp only [bellman]
  congr 1
  funext a
  simp only [qValue, one_mul, sum_prob_mul M step hdet]

-- An action of nonzero conditioned probability leads to a target of nonzero probability.
private theorem returnProb_ne_zero_of_condPolicy (h : ℕ) (s : S) (z : ℝ) (a : A)
    (hz : returnProb M b (h + 1) s z ≠ 0) (ha : condPolicy M b h s z a ≠ 0) :
    returnProb M b h (step s a) (z - M.reward s a) ≠ 0 := by
  rw [condPolicy, ite_eq_right hz, sum_prob_mul M step hdet] at ha
  exact right_ne_zero_of_mul (div_ne_zero_iff.1 ha).1

end Deterministic

/-- **In a deterministic world, conditioning on a return reached by the behaviour gets exactly that
return.** Let a world have finitely many states $s$ and a nonempty finite set of actions $a$,
rewards $r(s, a)$ and deterministic transitions: the action $a$ in $s$ leads to the state $s \cdot
a$ with probability $1$. Let $V_h(s)$ be the optimal value with $h$ steps left ($V_0 = 0$,
$V_{h+1}(s) = \max_a (r(s, a) + V_h(s \cdot a))$), and let $b_h(a \mid s)$ be a behaviour policy,
the probability of $a$ in $s$ with $h$ steps left. Let $m_h(s, z)$ be the probability that the
return of $h$ steps from $s$ under $b$ is $z$ ($m_0(s, z) = 1$ if $z = 0$ and $0$ otherwise,
$m_{h+1}(s, z) = \sum_a b_{h+1}(a \mid s)\, m_h(s \cdot a, z - r(s, a))$). With $h + 1$ steps left
and target $z$, the conditioned policy takes $a$ with probability $b_{h+1}(a \mid s)\, m_h(s \cdot
a, z - r(s, a)) / m_{h+1}(s, z)$, the probability of $a$ given that the return is $z$ (with
probability $b_{h+1}(a \mid s)$ if $m_{h+1}(s, z) = 0$), and it lowers its target by each reward
received. The formulas also apply to arbitrary real weights $b$. In that case the probability
expressions denote weights, the conclusion about probability $1$ means that the return weights are
$1$ at the target and $0$ elsewhere, and the mean denotes the recursively computed value. The
probability interpretation applies when $b$ is a law. Then, for every $h$ and $s$:

1. every return $w$ with $m_h(s, w) \ne 0$ satisfies $w \le V_h(s)$;
2. for every target $z$ with $m_h(s, z) \ne 0$, the conditioned policy gets the return $z$ with
   probability $1$, and its mean return is $z$;
3. if $m_{h+1}(s, V_{h+1}(s)) \ne 0$, every action $a$ that the conditioned policy with the target
   $V_{h+1}(s)$ takes with nonzero probability is optimal,
   $r(s, a) + V_h(s \cdot a) = V_{h+1}(s)$, and $m_h(s \cdot a, V_h(s \cdot a)) \ne 0$.

So, with the target $V_h(s)$, if $b$ reaches this return with positive probability, the
conditioned policy gets it with probability $1$: it is optimal from $s$.

Source: for a behaviour law and the target $V_h(s)$, the conclusion is known: D. Brandfonbrener, A.
Bietti, J. Buckman, R. Laroche and J. Bruna, *When does return-conditioned supervised learning work
for offline reinforcement learning?*, NeurIPS 2022 (not read; unverified), show that
return-conditioned supervised learning gives an optimal policy when the transitions are
deterministic and the optimal return has positive probability under the behaviour. Derived here:
items 1 to 3 in this form for arbitrary real weights, with their proofs. -/
theorem condReturnProb_of_deterministic [DecidableEq S] [Nonempty A] (M : MDP S A ℝ)
    (step : S → A → S) (hdet : ∀ s a s', M.prob s a s' = if s' = step s a then 1 else 0)
    (b : ℕ → S → A → ℝ) (h : ℕ) (s : S) :
    (∀ w, returnProb M b h s w ≠ 0 → w ≤ finiteHorizonValue M 1 h s) ∧
    (∀ z, returnProb M b h s z ≠ 0 →
      (∀ w, condReturnProb M b h s z w = if w = z then 1 else 0) ∧ condValue M b h s z = z) ∧
    (returnProb M b (h + 1) s (finiteHorizonValue M 1 (h + 1) s) ≠ 0 → ∀ a,
      condPolicy M b h s (finiteHorizonValue M 1 (h + 1) s) a ≠ 0 →
        M.reward s a + finiteHorizonValue M 1 h (step s a) = finiteHorizonValue M 1 (h + 1) s ∧
        returnProb M b h (step s a) (finiteHorizonValue M 1 h (step s a)) ≠ 0) := by
  -- the returns of nonzero probability are at most the optimal value
  have hle : ∀ h s w, returnProb M b h s w ≠ 0 → w ≤ finiteHorizonValue M 1 h s := by
    intro h
    induction h with
    | zero =>
      intro s w hw
      simp only [returnProb, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hw
      rw [hw, finiteHorizonValue_zero]
    | succ h ih =>
      intro s w hw
      rw [returnProb_succ_det M step hdet] at hw
      obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hw
      have h1 := ih _ _ (right_ne_zero_of_mul ha)
      rw [finiteHorizonValue_succ_det M step hdet]
      calc w ≤ M.reward s a + finiteHorizonValue M 1 h (step s a) := by linarith
        _ ≤ _ :=
          le_sup' (fun a ↦ M.reward s a + finiteHorizonValue M 1 h (step s a)) (mem_univ a)
  -- the conditioned policy attains its target
  have hcond : ∀ h s z, returnProb M b h s z ≠ 0 →
      (∀ w, condReturnProb M b h s z w = if w = z then 1 else 0) ∧ condValue M b h s z = z := by
    intro h
    induction h with
    | zero =>
      intro s z hz
      simp only [returnProb, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
      subst hz
      exact ⟨fun w ↦ rfl, rfl⟩
    | succ h ih =>
      intro s z hz
      have hsum := sum_condPolicy M b h s z hz
      refine ⟨fun w ↦ ?_, ?_⟩
      · simp only [condReturnProb, sum_prob_mul M step hdet]
        calc ∑ a, condPolicy M b h s z a *
              condReturnProb M b h (step s a) (z - M.reward s a) (w - M.reward s a)
            = ∑ a, condPolicy M b h s z a * (if w = z then 1 else 0) := by
              refine sum_congr rfl fun a _ ↦ ?_
              by_cases ha : condPolicy M b h s z a = 0
              · rw [ha, zero_mul, zero_mul]
              · rw [(ih _ _ (returnProb_ne_zero_of_condPolicy M step hdet b h s z a hz ha)).1]
                simp only [sub_left_inj]
          _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
      · simp only [condValue, sum_prob_mul M step hdet]
        calc ∑ a, condPolicy M b h s z a *
              (M.reward s a + condValue M b h (step s a) (z - M.reward s a))
            = ∑ a, condPolicy M b h s z a * z := by
              refine sum_congr rfl fun a _ ↦ ?_
              by_cases ha : condPolicy M b h s z a = 0
              · rw [ha, zero_mul, zero_mul]
              · rw [(ih _ _ (returnProb_ne_zero_of_condPolicy M step hdet b h s z a hz ha)).2]
                ring
          _ = z := by rw [← Finset.sum_mul, hsum, one_mul]
  refine ⟨hle h s, hcond h s, fun hV a ha ↦ ?_⟩
  have hm := returnProb_ne_zero_of_condPolicy M step hdet b h s _ a hV ha
  have h1 := hle _ _ _ hm
  have h2 : M.reward s a + finiteHorizonValue M 1 h (step s a) ≤
      finiteHorizonValue M 1 (h + 1) s := by
    rw [finiteHorizonValue_succ_det M step hdet]
    exact le_sup' (fun a ↦ M.reward s a + finiteHorizonValue M 1 h (step s a)) (mem_univ a)
  have heq : M.reward s a + finiteHorizonValue M 1 h (step s a) =
      finiteHorizonValue M 1 (h + 1) s := by linarith
  refine ⟨heq, ?_⟩
  rwa [show finiteHorizonValue M 1 (h + 1) s - M.reward s a =
    finiteHorizonValue M 1 h (step s a) by linarith] at hm

/-- **A four-state model with one potentially random transition.** For a real number $\varepsilon$,
the Markov decision process with the states $0, 1, 2, 3$ and the actions $0, 1$: from the state $0$,
the action $0$ gives the reward $1/2$ and leads to the state $1$, and the action $1$ gives the
reward $0$ and leads to the state $2$ with the weight $\varepsilon$ and to the state $3$ with the
weight $1 - \varepsilon$; the state $2$ gives the reward $1$, the states $1$ and $3$ give $0$, and
from the states $1, 2, 3$ every action stays in the same state.

Source: introduced here. -/
noncomputable def riskyWorld (ε : ℝ) : MDP (Fin 4) (Fin 2) ℝ where
  reward s a := if s = 0 then (if a = 0 then 1 / 2 else 0) else if s = 2 then 1 else 0
  prob s a s' := if s = 0 then
      (if a = 0 then (if s' = 1 then 1 else 0)
        else if s' = 2 then ε else if s' = 3 then 1 - ε else 0)
    else if s' = s then 1 else 0

/-- **In a random world, conditioning on the largest return can lose almost all the value.** Let $0
< \varepsilon < 1/2$ and consider a world with two steps, four states $0, 1, 2, 3$ and two actions.
From the state $0$, the sure action $0$ gives the reward $1/2$ and leads to the state $1$; the risky
action $1$ gives $0$ and leads to the state $2$ with probability $\varepsilon$ and to the state $3$
otherwise. The state $2$ gives the reward $1$, the states $1$ and $3$ give $0$, and the states $1,
2, 3$ do not change. Let $b_h(a \mid s)$ be numbers with $\sum_a b_h(a \mid s) = 1$, such as a
behaviour law (the probability of $a$ in $s$ with $h$ steps left), and $b_2(1 \mid 0) \ne 0$: the
risky action is used at the start. Write $r$ for the rewards, $P$ for the transition probabilities
and $m_h(s,z)$ for the weight of return $z$ over $h$ steps under $b$. With $h+1$ steps left in $s$
and target $z$, give $a$ the weight $b_{h+1}(a\mid
s)\sum_{s'}P(s,a,s')\,m_h(s',z-r(s,a))/m_{h+1}(s,z)$ when the denominator is nonzero, and
$b_{h+1}(a\mid s)$ otherwise, and lower the target by each reward received. For signed $b$ the
conclusions concern weights and the recursively computed value; they have the probability and mean
interpretations when $b$ is nonnegative. Then:

1. the return $1$ has nonzero weight from the state $0$ under $b$;
2. the policy conditioned on the return $1$ never takes the sure action at the start and always
   takes the risky one;
3. from the state $0$ it gets the return $1$ with probability $\varepsilon$ and the return $0$ with
   probability $1 - \varepsilon$;
4. its mean return from the state $0$ is $\varepsilon$;
5. the optimal value of two steps from the state $0$ is $1/2$.

So the best policy takes the sure action and gets $1/2$, while the conditioned policy gets
$\varepsilon$, although its target $1$ has positive probability under $b$ when $b$ is
nonnegative.

Source: that return-conditioned supervised learning can fail when the transitions are random is
shown in D. Brandfonbrener, A. Bietti, J. Buckman, R. Laroche and J. Bruna, *When does
return-conditioned supervised learning work for offline reinforcement learning?*, NeurIPS 2022 (not
read; unverified). Derived here: this world, its values, and the proofs. -/
theorem condPolicy_riskyWorld {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (b : ℕ → Fin 4 → Fin 2 → ℝ)
    (hb : ∀ h s, ∑ a, b h s a = 1) (hb1 : b 2 0 1 ≠ 0) :
    returnProb (riskyWorld ε) b 2 0 1 ≠ 0 ∧
    condPolicy (riskyWorld ε) b 1 0 1 0 = 0 ∧ condPolicy (riskyWorld ε) b 1 0 1 1 = 1 ∧
    (∀ w, condReturnProb (riskyWorld ε) b 2 0 1 w =
      ε * (if w = 1 then 1 else 0) + (1 - ε) * (if w = 0 then 1 else 0)) ∧
    condValue (riskyWorld ε) b 2 0 1 = ε ∧
    finiteHorizonValue (riskyWorld ε) 1 2 0 = 1 / 2 := by
  set M := riskyWorld ε
  have hb' : ∀ h s, b h s 0 + b h s 1 = 1 := fun h s ↦ by simpa [Fin.sum_univ_two] using hb h s
  have hsup : ∀ f : Fin 2 → ℝ, univ.sup' univ_nonempty f = max (f 0) (f 1) := fun f ↦
    le_antisymm (sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))
  -- one step from the absorbing states
  have hm2 : ∀ z, returnProb M b 1 2 z = if z = 1 then 1 else 0 := fun z ↦ by
    simp only [M, returnProb, riskyWorld, Fin.sum_univ_four, Fin.sum_univ_two]
    by_cases hz : z = 1 <;> simp [hz, sub_eq_zero, hb' 1 2]
  have hm1 : ∀ z, returnProb M b 1 1 z = if z = 0 then 1 else 0 := fun z ↦ by
    simp only [M, returnProb, riskyWorld, Fin.sum_univ_four, Fin.sum_univ_two]
    by_cases hz : z = 0 <;> simp [hz, hb' 1 1]
  have hm3 : ∀ z, returnProb M b 1 3 z = if z = 0 then 1 else 0 := fun z ↦ by
    simp only [M, returnProb, riskyWorld, Fin.sum_univ_four, Fin.sum_univ_two]
    by_cases hz : z = 0 <;> simp [hz, hb' 1 3]
  -- the probability of the return `1` from the start
  have hm : returnProb M b 2 0 1 = b 2 0 1 * ε := by
    rw [returnProb]
    simp only [Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [hm1, hm2, hm3]
    simp [M, riskyWorld]
    norm_num
  have hm0 : returnProb M b 2 0 1 ≠ 0 := by
    rw [hm]
    exact mul_ne_zero hb1 hε0.ne'
  -- the conditioned policy at the start
  have hπ0 : condPolicy M b 1 0 1 0 = 0 := by
    rw [condPolicy, ite_eq_right hm0]
    simp only [Fin.sum_univ_four, hm1, hm2, hm3]
    simp [M, riskyWorld]
    norm_num
  have hπ1 : condPolicy M b 1 0 1 1 = 1 := by
    rw [condPolicy, ite_eq_right hm0]
    simp only [Fin.sum_univ_four, hm1, hm2, hm3, hm]
    simp [M, riskyWorld, hb1, hε0.ne']
  -- the conditioned policy after the risky action: in the state `2` the target `1` is reached, in
  -- the state `3` it has probability `0` and the policy is `b`
  have hπ2 : ∀ a, condPolicy M b 0 2 1 a = b 1 2 a := fun a ↦ by
    rw [condPolicy, ite_eq_right (by rw [hm2, ite_eq_left rfl]; exact one_ne_zero), hm2,
      ite_eq_left rfl]
    simp [M, riskyWorld, returnProb]
  have hπ3 : ∀ a, condPolicy M b 0 3 1 a = b 1 3 a := fun a ↦ by
    rw [condPolicy, ite_eq_left (by rw [hm3, ite_eq_right one_ne_zero])]
  have hv2 : condValue M b 1 2 1 = 1 := by
    simp only [condValue, hπ2, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [M, riskyWorld, hb' 1 2]
  have hv3 : condValue M b 1 3 1 = 0 := by
    simp only [condValue, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [M, riskyWorld]
  have hw2 : ∀ w, condReturnProb M b 1 2 1 w = if w = 1 then 1 else 0 := fun w ↦ by
    simp only [condReturnProb, hπ2, Fin.sum_univ_two, Fin.sum_univ_four]
    by_cases hw : w = 1 <;> simp [M, riskyWorld, hw, sub_eq_zero, hb' 1 2]
  have hw3 : ∀ w, condReturnProb M b 1 3 1 w = if w = 0 then 1 else 0 := fun w ↦ by
    simp only [condReturnProb, hπ3, Fin.sum_univ_two, Fin.sum_univ_four]
    by_cases hw : w = 0 <;> simp [M, riskyWorld, hw, hb' 1 3]
  have hr01 : M.reward 0 1 = 0 := by simp [M, riskyWorld]
  have hval : condValue M b 2 0 1 = ε := by
    rw [condValue]
    simp only [Fin.sum_univ_two, hπ0, hπ1, zero_mul, zero_add, one_mul, Fin.sum_univ_four, hr01,
      sub_zero, hv2, hv3]
    simp [M, riskyWorld]
  have hlaw : ∀ w, condReturnProb M b 2 0 1 w =
      ε * (if w = 1 then 1 else 0) + (1 - ε) * (if w = 0 then 1 else 0) := fun w ↦ by
    rw [condReturnProb]
    simp only [Fin.sum_univ_two, hπ0, hπ1, zero_mul, zero_add, one_mul, Fin.sum_univ_four, hr01,
      sub_zero, hw2, hw3]
    simp [M, riskyWorld]
  -- the optimal value
  have hV1 : ∀ s, finiteHorizonValue M 1 1 s = M.reward s 0 := fun s ↦ by
    rw [finiteHorizonValue_succ, finiteHorizonValue_zero]
    simp only [bellman]
    rw [hsup]
    simp only [qValue, mul_zero, sum_const_zero, add_zero]
    fin_cases s <;> simp [M, riskyWorld]
  have hV : finiteHorizonValue M 1 2 0 = 1 / 2 := by
    rw [finiteHorizonValue_succ]
    simp only [bellman]
    rw [hsup]
    simp only [qValue, one_mul, hV1, Fin.sum_univ_four]
    simp [M, riskyWorld]
    linarith
  exact ⟨hm0, hπ0, hπ1, hlaw, hval, hV⟩

end Cslib.MachineLearning.ReturnConditioning
