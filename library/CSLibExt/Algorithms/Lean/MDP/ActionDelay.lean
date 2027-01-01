/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP

/-!
# Acting with a delay

When every action takes effect $d$ steps after it is chosen, a planner knows the present state and
the $d$ actions already on their way. For a finite Markov decision process with nonempty actions and
$0 \le \gamma < 1$, the value with delay $d$ is at most the expected discounted reward of the
pending actions plus $\gamma^d$ times the expected optimal value of the original process at the
state they reach. The bound is attained for deterministic dynamics and can be strict for random
transitions and $\gamma > 0$.

## Results

* `delayed_value_le`: with no delay the value is that of the original process; one more step of
  delay cannot increase it, $V_{d+1}(s, (u, a)) \le Q_d((s, u), a) \le V_d(s, u)$; the value with a
  delay is at most the reward already decided plus $\gamma^d$ times the mean optimal value of the
  original process in the state in which the next chosen action acts; and for deterministic dynamics
  the first of these inequalities and the last bound are equalities.
* `exists_delay_loss`: with two states, two actions, uniform transitions and the reward $1$ when
  the action names the state, one step of delay loses $\gamma / (2(1 - \gamma))$ with respect to the
  prediction bound.

## Implementation notes

The delayed process `delayed M d` has the states `(s, u)` with `u : Fin d → A` the pending actions,
oldest first. Choosing `a` forms the queue `Fin.snoc u a`; its first entry acts (`acting u a`, which
is `a` itself when `d = 0`) and the rest is the new queue (`push u a`). The comparison with delay
`d + 1` uses the extended queue `Fin.snoc u a`, not the next queue `push u a` of the process with
delay `d`. Values are `optimalValue` and `qValue` of these processes. The reward already decided is
`decidedReward`, the law of the state in which the next chosen action acts is `predictedLaw`, and,
for deterministic transitions `f`, that state is `predictedState f`.

Proof ideas. Let $U(s, w) = r(s, w_0) + \gamma \sum_y P(y \mid s, w_0) V_d(y, (w_1, \dots, w_d))$,
which equals $Q_d((s, u), a)$ at $w = (u, a)$. Every action value of $U$ in the process with delay
$d + 1$ replaces $V_d$ by an action value $Q_d$, which is no larger. Thus $U$ dominates its Bellman
image and hence the optimal value. For deterministic dynamics one can choose an action maximizing
$Q_d$ at the unique next state and queue, so $U$ is a fixed point. The prediction bound follows by
induction on $d$: its entire right side at delay $d + 1$ is given by the formula for $U$ with $V_d$
replaced by the bound at delay $d$. In the example, the value with one step of delay is found by
solving its Bellman equation.

## References

* K. V. Katsikopoulos and S. E. Engelbrecht, *Markov Decision Processes with Delays and
  Asynchronous Cost Collection*, IEEE Transactions on Automatic Control 48, 2003 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ActionDelay

open Finset

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]

/-! ### The delayed process -/

/-- **The action that acts when an action is chosen with pending actions.** Let $A$ be a set of
actions, $d$ a natural number, $u = (u_1, \dots, u_d)$ a sequence of pending actions, oldest first,
and $a$ an action. The acting action is the first entry of $(u_1, \dots, u_d, a)$: it is $u_1$ when
$d \ge 1$ and $a$ when $d = 0$.

Source: introduced here as notation. -/
def acting {d : ℕ} (u : Fin d → A) (a : A) : A := Fin.snoc (α := fun _ => A) u a 0

/-- **The pending actions after an action is chosen.** Let $A$ be a set of actions, $d$ a natural
number, $u = (u_1, \dots, u_d)$ a sequence of pending actions, oldest first, and $a$ an action. The
new sequence of pending actions is $(u_2, \dots, u_d, a)$, obtained from $(u_1, \dots, u_d, a)$ by
removing its first entry; it is empty when $d = 0$.

Source: introduced here as notation. -/
def push {d : ℕ} (u : Fin d → A) (a : A) : Fin d → A := Fin.tail (Fin.snoc (α := fun _ => A) u a)

/-- **The Markov decision process with a delay of the actions.** Let $S$ be a finite set of states
and $A$ a finite set of actions, with real rewards $r(s, a)$ and real transition numbers $P(y \mid
s, a)$ of a Markov decision process. For a natural number $d$, the process with delay $d$ has the
states $(s, u)$ with $s \in S$ and $u = (u_1, \dots, u_d) \in A^d$, the pending actions, oldest
first, and the actions $A$. Choosing $a$ at $(s,u)$ gives reward $r(s,b)$ and transition number $P(y
\mid s,b)$ to $(y,v)$, where $b$ is the first entry of $(u_1, \dots, u_d,a)$ and $v$ is the
remaining queue. For $d=0$, $b=a$ and $v$ is empty. Every other move has number $0$. With $d = 0$
this is the original process.

Source: the reduction of a process with a constant delay of the actions to a process on the states
augmented with the pending actions is in K. V. Katsikopoulos and S. E. Engelbrecht, *Markov Decision
Processes with Delays and Asynchronous Cost Collection*, IEEE Transactions on Automatic Control 48,
2003 (not read; unverified). -/
def delayed (M : MDP S A ℝ) (d : ℕ) : MDP (S × (Fin d → A)) A ℝ where
  reward x a := M.reward x.1 (acting x.2 a)
  prob x a y := if y.2 = push x.2 a then M.prob x.1 (acting x.2 a) y.1 else 0

/-- **The reward already decided by pending actions.** Let $S$ be a finite set of states and $A$ a
finite set of actions, with real rewards $r(s, a)$ and real transition numbers $P(y \mid s, a)$ of a
Markov decision process. Let $\gamma$ be real. For a state $s$ and pending actions $u = (u_1, \dots,
u_d)$, oldest first, the reward already decided is $R_0(s, ()) = 0$ and $R_d(s, u) = r(s, u_1) +
\gamma \sum_y P(y \mid s, u_1)\, R_{d-1}(y, (u_2, \dots, u_d))$ for $d \ge 1$; for transition
probabilities it is $\sum_{j < d} \gamma^j \mathbb{E}[r(s_j, u_{j+1})]$, with $s_0 = s$ and $s_j
\sim P(\cdot \mid s_{j-1}, u_j)$.

Source: introduced here. -/
noncomputable def decidedReward (M : MDP S A ℝ) (γ : ℝ) : (d : ℕ) → S → (Fin d → A) → ℝ
  | 0, _, _ => 0
  | d + 1, s, u => M.reward s (u 0) + γ * ∑ y, M.prob s (u 0) y * decidedReward M γ d y (Fin.tail u)

/-- **Transition weights after the pending actions, giving the predicted state law for stochastic
transitions.** Let $S$ be a finite set of states and $A$ a finite set of actions, with real rewards
$r(s, a)$ and real transition numbers $P(y \mid s, a)$ of a Markov decision process. For a state $s$
and pending actions $u = (u_1, \dots, u_d)$, oldest first, let $b_{s, ()}$ be the function equal to
$1$ at $s$ and $0$ elsewhere, and $b_{s, u}(z) = \sum_y P(y \mid s, u_1)\, b_{y, (u_2, \dots,
u_d)}(z)$ for $d \ge 1$; for transition probabilities, $b_{s, u}$ is the law of the state reached
from $s$ after the $d$ pending actions.

Source: introduced here. -/
noncomputable def predictedLaw (M : MDP S A ℝ) : (d : ℕ) → S → (Fin d → A) → S → ℝ
  | 0, s, _, z => if z = s then 1 else 0
  | d + 1, s, u, z => ∑ y, M.prob s (u 0) y * predictedLaw M d y (Fin.tail u) z

/-- **The state in which the next chosen action acts, for deterministic dynamics.** Let $S$ and $A$
be sets and $f : S \times A \to S$. For a state $s$ and pending actions $u = (u_1, \dots, u_d)$,
oldest first, the predicted state is $f(\cdots f(f(s, u_1), u_2) \cdots, u_d)$, and $s$ when $d =
0$.

Source: introduced here as notation. -/
def predictedState (f : S → A → S) : (d : ℕ) → S → (Fin d → A) → S
  | 0, s, _ => s
  | d + 1, s, u => predictedState f d (f s (u 0)) (Fin.tail u)

/-! ### The queue -/

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma acting_zero (u : Fin 0 → A) (a : A) : acting u a = a :=
  Fin.snoc_last (α := fun _ => A) a u

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma acting_succ {d : ℕ} (w : Fin (d + 1) → A) (b : A) : acting w b = w 0 :=
  Fin.snoc_castSucc (α := fun _ => A) b w 0

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma push_succ {d : ℕ} (w : Fin (d + 1) → A) (b : A) :
    push w b = Fin.snoc (α := fun _ => A) (Fin.tail w) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [push, Fin.tail, Fin.succ_last, Fin.snoc_last]
  · simp only [push, Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma acting_snoc_init {d : ℕ} (w : Fin (d + 1) → A) :
    acting (Fin.init w) (w (Fin.last d)) = w 0 := by
  simp only [acting, Fin.snoc_init_self]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma push_snoc_init {d : ℕ} (w : Fin (d + 1) → A) :
    push (Fin.init w) (w (Fin.last d)) = Fin.tail w := by
  simp only [push, Fin.snoc_init_self]

omit [DecidableEq S] [Nonempty A] in
/-- **The process with a delay of a stochastic process is stochastic.** Let a Markov decision
process have finitely many states and actions and transition numbers $P(y \mid s, a)$ that are
nonnegative and sum to $1$ over $y$. Then for every natural number $d$ the transition numbers of the
process with delay $d$ are nonnegative and sum to $1$ over the next states.

Source: derived here. -/
theorem delayed_stochastic {M : MDP S A ℝ} (hM : M.Stochastic) (d : ℕ) :
    (delayed M d).Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · simp only [delayed]
    split_ifs
    · exact hM.1 _ _ _
    · exact le_rfl
  · simp only [delayed]
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_true]
    exact hM.2 _ _

omit [DecidableEq S] [Nonempty A] in
-- The action values of the delayed process.
private lemma qValue_delayed (M : MDP S A ℝ) (γ : ℝ) {d : ℕ} (W : S × (Fin d → A) → ℝ) (s : S)
    (u : Fin d → A) (a : A) :
    qValue (delayed M d) γ W (s, u) a = M.reward s (acting u a) +
      γ * ∑ y, M.prob s (acting u a) y * W (y, push u a) := by
  simp only [qValue, delayed, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]

/-! ### Values of the delayed processes -/

variable {M : MDP S A ℝ} {γ : ℝ}

omit [DecidableEq A] in
-- An action value is at most the optimal value.
private lemma qValue_le_optimalValue {T : Type*} [Fintype T] {N : MDP T A ℝ} (hN : N.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : T) (a : A) :
    qValue N γ (optimalValue N γ hN hγ0 hγ1) x a ≤ optimalValue N γ hN hγ0 hγ1 x :=
  (Finset.le_sup' _ (mem_univ a)).trans_eq (congrFun (bellman_optimalValue hN hγ0 hγ1) x)

omit [DecidableEq A] in
-- The optimal value is an action value at a maximizing action.
private lemma exists_qValue_eq_optimalValue {T : Type*} [Fintype T] {N : MDP T A ℝ}
    (hN : N.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : T) :
    ∃ a, qValue N γ (optimalValue N γ hN hγ0 hγ1) x a = optimalValue N γ hN hγ0 hγ1 x := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    (qValue N γ (optimalValue N γ hN hγ0 hγ1) x)
  refine ⟨a, ?_⟩
  rw [← ha]
  exact congrFun (bellman_optimalValue hN hγ0 hγ1) x

omit [DecidableEq S] in
-- With no delay the optimal value is that of `M`.
private lemma optimalValue_delayed_zero (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (u : Fin 0 → A) :
    optimalValue (delayed M 0) γ (delayed_stochastic hM 0) hγ0 hγ1 (s, u) =
      optimalValue M γ hM hγ0 hγ1 s := by
  set W : S × (Fin 0 → A) → ℝ := fun x => optimalValue M γ hM hγ0 hγ1 x.1 with hW
  have hq : ∀ (x : S × (Fin 0 → A)) a, qValue (delayed M 0) γ W x a =
      qValue M γ (optimalValue M γ hM hγ0 hγ1) x.1 a := fun x a => by
    rw [qValue_delayed, acting_zero]
    rfl
  have hb : bellman (delayed M 0) γ W = W := by
    funext x
    simp only [bellman, hq]
    exact congrFun (bellman_optimalValue hM hγ0 hγ1) x.1
  rw [← eq_optimalValue_of_bellman_eq (delayed_stochastic hM 0) hγ0 hγ1 hb]

omit [DecidableEq S] in
-- The bound of one more step of delay: `r(s, w₀) + γ ∑ y, P(y | s, w₀) V_d(y, (w₁, …))`.
private noncomputable def upper (M : MDP S A ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (d : ℕ) (x : S × (Fin (d + 1) → A)) : ℝ :=
  M.reward x.1 (x.2 0) + γ * ∑ y, M.prob x.1 (x.2 0) y *
    optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1 (y, Fin.tail x.2)

omit [DecidableEq S] in
private lemma upper_snoc (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (d : ℕ) (s : S)
    (u : Fin d → A) (a : A) :
    upper M hM hγ0 hγ1 d (s, Fin.snoc (α := fun _ => A) u a) =
      qValue (delayed M d) γ (optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1)
        (s, u) a := by
  rw [qValue_delayed]
  rfl

omit [DecidableEq S] in
private lemma qValue_upper (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (d : ℕ) (s : S)
    (w : Fin (d + 1) → A) (b : A) :
    qValue (delayed M (d + 1)) γ (upper M hM hγ0 hγ1 d) (s, w) b = M.reward s (w 0) +
      γ * ∑ y, M.prob s (w 0) y * qValue (delayed M d) γ
        (optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1) (y, Fin.tail w) b := by
  rw [qValue_delayed, acting_succ, push_succ]
  simp only [upper_snoc]

omit [DecidableEq S] in
-- One more step of delay: `V_{d+1} ≤` the bound.
private lemma optimalValue_succ_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (d : ℕ) :
    optimalValue (delayed M (d + 1)) γ (delayed_stochastic hM (d + 1)) hγ0 hγ1 ≤
      upper M hM hγ0 hγ1 d := by
  refine (DiscountedLP.isLeast_primalFeasible (delayed_stochastic hM (d + 1)) hγ0 hγ1).2 ?_
  rintro ⟨s, w⟩ b
  rw [qValue_upper]
  simp only [upper]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) hγ0)
  exact mul_le_mul_of_nonneg_left (qValue_le_optimalValue _ hγ0 hγ1 _ b) (hM.1 _ _ _)

omit [DecidableEq A] [Nonempty A] in
-- A sum against a point mass.
private lemma sum_point_mass (z : S) (g : S → ℝ) :
    ∑ y, (if y = z then (1 : ℝ) else 0) * g y = g z := by
  simp [ite_mul]

-- For deterministic transitions the bound of one more step of delay is the optimal value.
private lemma optimalValue_succ_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (f : S → A → S) (hf : ∀ s a y, M.prob s a y = if y = f s a then 1 else 0) (d : ℕ) :
    optimalValue (delayed M (d + 1)) γ (delayed_stochastic hM (d + 1)) hγ0 hγ1 =
      upper M hM hγ0 hγ1 d := by
  symm
  refine eq_optimalValue_of_bellman_eq (delayed_stochastic hM (d + 1)) hγ0 hγ1 ?_
  funext x
  obtain ⟨s, w⟩ := x
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) ?_
  · rw [qValue_upper]
    simp only [upper]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) hγ0)
    exact mul_le_mul_of_nonneg_left (qValue_le_optimalValue _ hγ0 hγ1 _ b) (hM.1 _ _ _)
  · obtain ⟨b, hb⟩ := exists_qValue_eq_optimalValue (delayed_stochastic hM d) hγ0 hγ1
      (f s (w 0), Fin.tail w)
    refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_univ b))
    rw [qValue_upper]
    simp only [upper, hf, sum_point_mass, hb]

/-! ### The prediction bound -/

-- The right side of the prediction bound: `R(s, u) + γ^d ∑ y, b_{s,u}(y) V*(y)`.
private noncomputable def bound (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) (d : ℕ) (s : S)
    (u : Fin d → A) : ℝ :=
  decidedReward M γ d s u + γ ^ d * ∑ y, predictedLaw M d s u y * V y

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma bound_zero (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) (s : S) (u : Fin 0 → A) :
    bound M γ V 0 s u = V s := by
  simp [bound, decidedReward, predictedLaw]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma bound_succ (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) (d : ℕ) (s : S)
    (w : Fin (d + 1) → A) :
    bound M γ V (d + 1) s w =
      M.reward s (w 0) + γ * ∑ y, M.prob s (w 0) y * bound M γ V d y (Fin.tail w) := by
  simp only [bound, decidedReward, predictedLaw]
  have h : ∑ z, (∑ y, M.prob s (w 0) y * predictedLaw M d y (Fin.tail w) z) * V z =
      ∑ y, M.prob s (w 0) y * ∑ z, predictedLaw M d y (Fin.tail w) z * V z := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  rw [h]
  simp only [mul_add, sum_add_distrib, mul_sum, pow_succ]
  ring_nf

omit [Fintype A] [DecidableEq A] [Nonempty A] in
private lemma bound_succ_det (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) (f : S → A → S)
    (hf : ∀ s a y, M.prob s a y = if y = f s a then 1 else 0) (d : ℕ) (s : S)
    (w : Fin (d + 1) → A) :
    decidedReward M γ (d + 1) s w + γ ^ (d + 1) * V (predictedState f (d + 1) s w) =
      M.reward s (w 0) + γ * (decidedReward M γ d (f s (w 0)) (Fin.tail w) +
        γ ^ d * V (predictedState f d (f s (w 0)) (Fin.tail w))) := by
  simp only [decidedReward, predictedState, hf, sum_point_mass, pow_succ]
  ring

/-! ### The theorems -/

/-- **In a finite Markov decision process with nonempty actions and $0 \le \gamma < 1$, an extra
pending action cannot increase optimal value. For deterministic dynamics, the longer queue has the
action value of its last action at the shorter queue, and the prediction bound is attained.** Let a
Markov decision process have finitely many states and actions (at least one action), rewards $r(s,
a)$ and transition probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$ over $y$, and
let $0 \le \gamma < 1$. For $d \ge 0$, the process with delay $d$ has the states $(s, u)$, where
$u = (u_1, \dots, u_d)$ are the pending actions, oldest first. For $d \ge 1$, choosing $a$ at $(s,
u)$ gives the reward $r(s, u_1)$, the next state $y \sim P(\cdot \mid s, u_1)$ and the queue $(u_2,
\dots, u_d, a)$. For $d = 0$, $a$ acts at once and the queue stays empty. Let $V_d$ be the optimal
value of this process with discount $\gamma$ and $Q_d((s, u), a)$ its action values, the reward of
choosing $a$ at $(s, u)$ plus $\gamma$ times the mean of $V_d$ at the next state; let $V^*$ be the
optimal value of the original process. For pending actions $u$ from a state $s$, let $s_0 = s$ and
$s_j \sim P(\cdot \mid s_{j-1}, u_j)$; let $R_d(s, u) = \sum_{j < d} \gamma^j \mathbb{E}[r(s_j,
u_{j+1})]$ be the reward already decided and $b_{s,u}$ the law of $s_d$. Then:

1. for every state $s$, with no pending action, $V_0(s) = V^*(s)$;
2. for all $d$, $s$, pending actions $u$ and every action $a$, $V_{d+1}(s, (u, a)) \le Q_d((s, u),
   a) \le V_d(s, u)$: the action $a$ is fixed in the longer queue;
3. for all $d$ and $s$, the largest value of $V_{d+1}(s, \cdot)$ over the queues is at most the
   largest value of $V_d(s, \cdot)$;
4. for all $d$, $s$ and $u$, $V_d(s, u) \le R_d(s, u) + \gamma^d \sum_y b_{s,u}(y) V^*(y)$;
5. if the transitions are deterministic, $P(\cdot \mid s, a)$ the point mass at $f(s, a)$, then
   $V_{d+1}(s, (u, a)) = Q_d((s, u), a)$ and
   $V_d(s, u) = R_d(s, u) + \gamma^d V^*(f(\cdots f(f(s, u_1), u_2) \cdots, u_d))$ for all $d$, $s$,
   $u$ and $a$.

Source: derived here. The process with delay $d$ on the states augmented with the pending actions is
the reduction of K. V. Katsikopoulos and S. E. Engelbrecht, *Markov Decision Processes with Delays
and Asynchronous Cost Collection*, IEEE Transactions on Automatic Control 48, 2003 (not read;
unverified). -/
theorem delayed_value_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ s (u : Fin 0 → A), optimalValue (delayed M 0) γ (delayed_stochastic hM 0) hγ0 hγ1 (s, u) =
      optimalValue M γ hM hγ0 hγ1 s) ∧
    (∀ d s (u : Fin d → A) a,
      optimalValue (delayed M (d + 1)) γ (delayed_stochastic hM (d + 1)) hγ0 hγ1
          (s, Fin.snoc (α := fun _ => A) u a) ≤
        qValue (delayed M d) γ (optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1)
          (s, u) a ∧
      qValue (delayed M d) γ (optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1)
          (s, u) a ≤ optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1 (s, u)) ∧
    (∀ d s, univ.sup' univ_nonempty (fun w : Fin (d + 1) → A =>
        optimalValue (delayed M (d + 1)) γ (delayed_stochastic hM (d + 1)) hγ0 hγ1 (s, w)) ≤
      univ.sup' univ_nonempty (fun u : Fin d → A =>
        optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1 (s, u))) ∧
    (∀ d s (u : Fin d → A), optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1 (s, u) ≤
      decidedReward M γ d s u + γ ^ d * ∑ y, predictedLaw M d s u y *
        optimalValue M γ hM hγ0 hγ1 y) ∧
    ∀ f : S → A → S, (∀ s a y, M.prob s a y = if y = f s a then 1 else 0) →
      (∀ d s (u : Fin d → A) a,
        optimalValue (delayed M (d + 1)) γ (delayed_stochastic hM (d + 1)) hγ0 hγ1
            (s, Fin.snoc (α := fun _ => A) u a) =
          qValue (delayed M d) γ (optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1)
            (s, u) a) ∧
      ∀ d s (u : Fin d → A),
        optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1 (s, u) =
          decidedReward M γ d s u +
            γ ^ d * optimalValue M γ hM hγ0 hγ1 (predictedState f d s u) := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have item1 : ∀ d s (u : Fin d → A) a,
      optimalValue (delayed M (d + 1)) γ (delayed_stochastic hM (d + 1)) hγ0 hγ1
          (s, Fin.snoc (α := fun _ => A) u a) ≤
        qValue (delayed M d) γ (optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1)
          (s, u) a := fun d s u a => by
    rw [← upper_snoc]
    exact optimalValue_succ_le hM hγ0 hγ1 d _
  -- the value with one more step of delay is below the value of the older queue
  have hinit : ∀ d s (w : Fin (d + 1) → A),
      optimalValue (delayed M (d + 1)) γ (delayed_stochastic hM (d + 1)) hγ0 hγ1 (s, w) ≤
        optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1 (s, Fin.init w) :=
    fun d s w => by
      have h := item1 d s (Fin.init w) (w (Fin.last d))
      rw [Fin.snoc_init_self] at h
      exact h.trans (qValue_le_optimalValue _ hγ0 hγ1 _ _)
  refine ⟨optimalValue_delayed_zero hM hγ0 hγ1, fun d s u a => ⟨item1 d s u a,
    qValue_le_optimalValue _ hγ0 hγ1 _ _⟩, fun d s => ?_, ?_, fun f hf => ?_⟩
  · refine Finset.sup'_le _ _ fun w _ => (hinit d s w).trans ?_
    exact Finset.le_sup' (fun u : Fin d → A =>
      optimalValue (delayed M d) γ (delayed_stochastic hM d) hγ0 hγ1 (s, u)) (mem_univ _)
  · intro d
    induction d with
    | zero =>
      intro s u
      rw [optimalValue_delayed_zero hM]
      exact le_of_eq (bound_zero M γ Vs s u).symm
    | succ d ih =>
      intro s w
      refine (optimalValue_succ_le hM hγ0 hγ1 d (s, w)).trans ?_
      change upper M hM hγ0 hγ1 d (s, w) ≤ bound M γ Vs (d + 1) s w
      rw [bound_succ]
      simp only [upper]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) hγ0)
      exact mul_le_mul_of_nonneg_left (ih y (Fin.tail w)) (hM.1 _ _ _)
  · refine ⟨fun d s u a => ?_, fun d => ?_⟩
    · rw [optimalValue_succ_eq hM hγ0 hγ1 f hf, upper_snoc]
    · induction d with
      | zero =>
        intro s u
        rw [optimalValue_delayed_zero hM]
        simp [decidedReward, predictedState, hVs]
      | succ d ih =>
        intro s w
        rw [optimalValue_succ_eq hM hγ0 hγ1 f hf, bound_succ_det M γ Vs f hf]
        simp only [upper, hf, sum_point_mass]
        rw [ih]

/-! ### A delay can cost -/

-- The process of the example: two states and two actions, the next state uniform whatever the
-- action, and the reward `1` when the action names the state.
private noncomputable def exMDP : MDP Bool Bool ℝ :=
  ⟨fun s a => if a = s then 1 else 0, fun _ _ _ => 1 / 2⟩

private lemma exMDP_stochastic : exMDP.Stochastic :=
  ⟨fun _ _ _ => by simp [exMDP], fun _ _ => by simp [exMDP]⟩

/-- **For every $0 \le \gamma < 1$, there is a two-state, two-action Markov decision process with
uniform transitions whose loss against the prediction bound with one step of delay is $\gamma /
(2(1 - \gamma))$.** Let $0 \le \gamma < 1$. Consider the Markov decision process whose states and
actions are the two truth values, with the next state uniform whatever the action, $P(y \mid s, a) =
\frac{1}{2}$, and the reward $r(s, a) = 1$ if $a = s$ and $0$ otherwise. Let $V^*$ be its optimal
value, $V_1$ the optimal value of the process with delay $1$, whose states are pairs $(s, u)$ of a
state and the pending action $u$, and, for such a pair, $R_1(s, u) = r(s, u)$ the reward already
decided and $b_{s,u} = P(\cdot \mid s, u)$ the law of the next state. Then:

1. $V^*(s) = \frac{1}{1 - \gamma}$ for every state $s$;
2. $V_1(s, u) = r(s, u) + \frac{\gamma}{2(1 - \gamma)}$ for every pair $(s, u)$;
3. $R_1(s, u) + \gamma \sum_y b_{s,u}(y) V^*(y) - V_1(s, u) = \frac{\gamma}{2(1 - \gamma)}$;
4. if $\gamma > 0$, then $V_1(s, u) < R_1(s, u) + \gamma \sum_y b_{s,u}(y) V^*(y)$.

Source: derived here. -/
theorem exists_delay_loss {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (M : MDP Bool Bool ℝ) (hM : M.Stochastic),
      (∀ s a y, M.prob s a y = 1 / 2) ∧ (∀ s a, M.reward s a = if a = s then 1 else 0) ∧
      (∀ s, optimalValue M γ hM hγ0 hγ1 s = 1 / (1 - γ)) ∧
      ∀ s (u : Fin 1 → Bool),
        optimalValue (delayed M 1) γ (delayed_stochastic hM 1) hγ0 hγ1 (s, u) =
          (if u 0 = s then 1 else 0) + γ / (2 * (1 - γ)) ∧
        decidedReward M γ 1 s u + γ ^ 1 * ∑ y, predictedLaw M 1 s u y *
            optimalValue M γ hM hγ0 hγ1 y -
          optimalValue (delayed M 1) γ (delayed_stochastic hM 1) hγ0 hγ1 (s, u) =
            γ / (2 * (1 - γ)) ∧
        (0 < γ → optimalValue (delayed M 1) γ (delayed_stochastic hM 1) hγ0 hγ1 (s, u) <
          decidedReward M γ 1 s u + γ ^ 1 * ∑ y, predictedLaw M 1 s u y *
            optimalValue M γ hM hγ0 hγ1 y) := by
  have hγ : 0 < 1 - γ := by linarith
  have hM := exMDP_stochastic
  -- the optimal value of the process is `1 / (1 - γ)`
  have hV : ∀ s, optimalValue exMDP γ hM hγ0 hγ1 s = 1 / (1 - γ) := by
    have hq : ∀ s a, qValue exMDP γ (fun _ => 1 / (1 - γ)) s a =
        (if a = s then 1 else 0) + γ * (1 / (1 - γ)) := fun s a => by
      simp only [qValue, exMDP, Fintype.sum_bool]
      ring
    have hb : bellman exMDP γ (fun _ => 1 / (1 - γ)) = fun _ => 1 / (1 - γ) := by
      funext s
      refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
      · rw [hq]
        have : (if a = s then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have e : 1 / (1 - γ) = 1 + γ * (1 / (1 - γ)) := by field_simp; ring
        linarith
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_univ s))
        rw [hq]
        simp only [↓reduceIte]
        field_simp
        ring
    intro s
    rw [← eq_optimalValue_of_bellman_eq hM hγ0 hγ1 hb]
  -- the value with one step of delay
  set c := γ / (2 * (1 - γ)) with hc
  have hc' : c = γ * (1 / 2 + c) := by rw [hc]; field_simp; ring
  have hW : ∀ s (u : Fin 1 → Bool), optimalValue (delayed exMDP 1) γ
      (delayed_stochastic hM 1) hγ0 hγ1 (s, u) = (if u 0 = s then 1 else 0) + c := by
    set W : Bool × (Fin 1 → Bool) → ℝ := fun x => (if x.2 0 = x.1 then 1 else 0) + c with hWdef
    have hq : ∀ x b, qValue (delayed exMDP 1) γ W x b = W x := fun x b => by
      obtain ⟨s, u⟩ := x
      rw [qValue_delayed, acting_succ, push_succ]
      simp only [hWdef, exMDP, Fintype.sum_bool]
      have h0 : Fin.snoc (α := fun _ => Bool) (Fin.tail u) b 0 = b := by
        exact Fin.snoc_last (α := fun _ => Bool) b (Fin.tail u)
      simp only [h0]
      cases b <;> simp <;> linarith
    have hb : bellman (delayed exMDP 1) γ W = W := by
      funext x
      simp only [bellman, hq]
      exact Finset.sup'_const _ _
    intro s u
    rw [← eq_optimalValue_of_bellman_eq (delayed_stochastic hM 1) hγ0 hγ1 hb]
  -- the prediction bound
  have hB : ∀ s (u : Fin 1 → Bool), decidedReward exMDP γ 1 s u + γ ^ 1 *
      ∑ y, predictedLaw exMDP 1 s u y * optimalValue exMDP γ hM hγ0 hγ1 y =
        (if u 0 = s then 1 else 0) + γ * (1 / (1 - γ)) := fun s u => by
    simp only [decidedReward, predictedLaw, hV, Fintype.sum_bool]
    simp only [exMDP]
    cases s <;> simp only [pow_one, mul_zero, add_zero, ite_true, ite_false, Bool.true_eq_false,
      Bool.false_eq_true, mul_one] <;> ring
  refine ⟨exMDP, hM, fun _ _ _ => rfl, fun _ _ => rfl, hV, fun s u => ⟨hW s u, ?_, fun hγp => ?_⟩⟩
  · rw [hB, hW, hc]
    field_simp
    ring
  · rw [hB, hW]
    have : c < γ * (1 / (1 - γ)) := by
      rw [hc, div_lt_iff₀ (by positivity)]
      field_simp
      nlinarith
    linarith

end Cslib.Algorithms.Lean.MarkovDecision.ActionDelay
