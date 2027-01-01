/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# A bound on the loss of transfer with successor features, attained for exact estimates

Several tasks share the transitions of a Markov decision process and differ only by the weights $v$
of their rewards $r_v(s, a) = \langle \phi(s, a), v \rangle$, for features $\phi$ with values in a
real inner product space. For finitely many states, finitely many actions with at least one,
stochastic transitions and $0 \le \gamma < 1$, the successor features $\psi^\pi$ of a deterministic
stationary policy give its action values on every task: $Q_v^\pi = \langle \psi^\pi,v\rangle$. A
policy that acts greedily for the largest of the estimated values of known policies solves a new
task approximately. This file bounds the loss of such a policy and shows that, for exact estimates
of the values, the bound is attained.

## Results

* `transfer_loss_le`: the successor features are the unique solution of their equation and give
  the action values of every task. If the estimated values are accurate up to $\varepsilon$, the
  greedy policy $\pi$ satisfies $V_w^*(s) - V_w^\pi(s) \le \gamma D + 2\varepsilon / (1 - \gamma)$
  whenever a known policy $\pi_j$ has $V_w^* - V_w^{\pi_j} \le D$ everywhere. If $\pi_j$ is optimal
  for a task whose rewards differ from those of $w$ by at most $\delta$, then
  $V_w^*(s) - V_w^\pi(s) \le 2(\gamma\delta + \varepsilon) / (1 - \gamma)$.
* `exists_transfer_loss_eq`: for each $\delta \ge 0$ there is a three-state example with exact
  successor features and loss $2\gamma\delta/(1-\gamma)$, so the coefficient of $\delta$ is sharp
  for $\varepsilon=0$.

## Implementation notes

The transitions are those of `M : MDP S A ℝ`; the task with weights `v` is `task M φ v`, with the
same transitions and the rewards `⟪φ s a, v⟫_ℝ`. Policies are deterministic, `π : S → A`, and the
values are `policyValue`, `optimalValue` and `qValue`. The matrix $1 - \gamma P_\pi$ used in
`succFeatures M γ φ π` is invertible for stochastic $P_\pi$ and $0 \le \gamma < 1$. For an arbitrary
index type we require that each estimate at any state and action be matched or exceeded at that
state by some estimate at the chosen action; no maximum need exist.

Proof ideas. The identity $\langle \psi^\pi, v \rangle = Q_v^\pi$ holds for every solution of the
equation, because $\langle \psi(\cdot, \pi(\cdot)), v \rangle$ solves the Bellman equation of $\pi$;
uniqueness follows at each pair $(s,a)$ by taking $v = \psi(s,a) - \psi^\pi(s,a)$. For the loss
against a given member $j$ of the family, let $V = \sup_i V_w^{\pi_i}$, which is at most $V_w^*$.
The greedy condition gives $T^\pi V \ge Q_w^{\pi_i}(\cdot, a) - 2\varepsilon$ for every $i$ and $a$,
hence $T^\pi V \ge V - 2\varepsilon$, $V^\pi \ge V - 2\varepsilon / (1 - \gamma)$ and $V^\pi \ge
T^\pi V - 2\gamma\varepsilon / (1 - \gamma)$. At an optimal action $a^*$, $V_w^*(s) - Q_w^{\pi_j}(s,
a^*) = \gamma \sum_y P(y \mid s, a^*) (V_w^* - V_w^{\pi_j})(y) \le \gamma D$. A change of the
rewards by at most $\delta$ lowers every value by at most $\delta / (1 - \gamma)$, which gives $D =
2\delta / (1 - \gamma)$ for an optimal known policy. In the example, from the state $0$ the action
`true` leads to the state $1$ and `false` to the state $2$, both absorbing; the features are $0$ at
the state $0$, $\pm\delta$ at the state $1$ and $-\delta$ at the state $2$. The example uses weights
$0$ and $1$ for the known and new tasks. The known policy plays `false` everywhere and is optimal
for the zero rewards. Its two new-task action values at state $0$ tie at $-\gamma\delta/(1-\gamma)$,
so a greedy policy may go to state $2$, whereas an optimal policy can go to state $1$ and play
`true` there.

## References

* A. Barreto, W. Dabney, R. Munos, J. J. Hunt, T. Schaul, H. van Hasselt and D. Silver, *Successor
  Features for Transfer in Reinforcement Learning*, NeurIPS 2017 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SuccessorFeatures

open Finset

variable {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Definitions -/

/-- **Task with given weights.** Let $M$ be a Markov decision process with transition weights $P$,
let $E$ be a real inner product space, $\phi(s, a) \in E$ a feature for every state-action pair and
$v \in E$. The task with weights $v$ has the transition weights of $M$ and the rewards $r_v(s, a) =
\langle \phi(s, a), v \rangle$.

Source: the family of tasks sharing transitions and linear reward features in A. Barreto et al.,
*Successor Features for Transfer in Reinforcement Learning*, NeurIPS 2017 (not read; unverified),
here with state-action features. -/
def task (M : MDP S A ℝ) (φ : S → A → E) (v : E) : MDP S A ℝ :=
  ⟨fun s a => inner ℝ (φ s a) v, M.prob⟩

/-- **Transition matrix of a deterministic policy.** For a Markov decision process with transition
weights $P(z \mid y, a)$ and a deterministic stationary policy $\pi$, the matrix $P_\pi(y, z) = P(z
\mid y, \pi(y))$.

Source: `MarkovDecision.transitionMatrix`, under the name used in this file. -/
abbrev policyMatrix (M : MDP S A ℝ) (π : S → A) : Matrix S S ℝ := transitionMatrix M π

/-- **Successor features of a deterministic policy.** Let a finite Markov decision process have real
transition weights $P(y \mid s,a)$, let $\gamma$ be real, $\phi(s,a)$ features in a real inner
product space and $\pi$ a deterministic stationary policy, with $P_\pi(y,z)=P(z \mid y,\pi(y))$. The
successor features are $$\psi^\pi(s, a) = \phi(s, a) + \gamma \sum_y P(y \mid s, a) \sum_z (I -
\gamma P_\pi)^{-1}(y, z)\, \phi(z, \pi(z)),$$ where the inverse of a matrix that is not invertible
is read as $0$; for $0 \le \gamma < 1$ and transition probabilities the matrix $I - \gamma P_\pi$ is
invertible.

Source: the successor features of A. Barreto, W. Dabney, R. Munos, J. J. Hunt, T. Schaul, H. van
Hasselt and D. Silver, *Successor Features for Transfer in Reinforcement Learning*, NeurIPS 2017
(not read; unverified), written with the inverse of $I - \gamma P_\pi$. -/
noncomputable def succFeatures (M : MDP S A ℝ) (γ : ℝ) (φ : S → A → E) (π : S → A) :
    S → A → E := fun s a =>
  φ s a + γ • ∑ y, M.prob s a y • ∑ z, (1 - γ • policyMatrix M π)⁻¹ y z • φ z (π z)

variable {M : MDP S A ℝ} {γ : ℝ}

/-! ### Successor features -/

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- The transition matrix of a policy is row-stochastic.
private lemma policyMatrix_mem (hM : M.Stochastic) (π : S → A) [DecidableEq S] :
    policyMatrix M π ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨fun y z => hM.1 y (π y) z, fun y => hM.2 y (π y)⟩

omit [Fintype A] [Nonempty A] in
-- The state successor features `Ψ(y) = ψ(y, π(y))` solve `Ψ = φ_π + γ P_π Ψ`.
private lemma stateSF_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (φ : S → A → E)
    (π : S → A) (y : S) :
    ∑ z, (1 - γ • policyMatrix M π)⁻¹ y z • φ z (π z) = φ y (π y) +
      γ • ∑ x, M.prob y (π y) x • ∑ z, (1 - γ • policyMatrix M π)⁻¹ x z • φ z (π z) := by
  set N := (1 - γ • policyMatrix M π)⁻¹ with hN
  have hmul : (1 - γ • policyMatrix M π) * N = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.isUnit_one_sub_smul_of_mem_rowStochastic (policyMatrix_mem hM π)
        (by rwa [abs_of_nonneg hγ0])))
  have hNN : N = 1 + γ • (policyMatrix M π * N) := by
    rw [sub_mul, one_mul, Matrix.smul_mul] at hmul
    rw [← hmul]
    abel
  have hentry : ∀ z, N y z = (1 : Matrix S S ℝ) y z + γ * ∑ x, M.prob y (π y) x * N x z :=
    fun z => by
      conv_lhs => rw [hNN]
      simp [Matrix.mul_apply, policyMatrix, transitionMatrix]
  simp only [hentry, add_smul, sum_add_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    sum_ite_eq, mem_univ, ite_true, smul_sum, mul_smul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_smul, smul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_smul]

omit [Fintype A] [Nonempty A] in
-- The successor features solve their equation.
private lemma succFeatures_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (φ : S → A → E) (π : S → A) (s : S) (a : A) :
    succFeatures M γ φ π s a =
      φ s a + γ • ∑ y, M.prob s a y • succFeatures M γ φ π y (π y) := by
  have h : ∀ y, succFeatures M γ φ π y (π y) =
      ∑ z, (1 - γ • policyMatrix M π)⁻¹ y z • φ z (π z) := fun y =>
    (stateSF_eq hM hγ0 hγ1 φ π y).symm
  simp only [h]
  rfl

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- For a solution `ψ` of the successor-feature equation of `π`, `⟪ψ, v⟫` is the action value of
-- `π` for the task with weights `v`.
private lemma inner_eq_qValue (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (φ : S → A → E) (π : S → A) (ψ : S → A → E)
    (hψ : ∀ s a, ψ s a = φ s a + γ • ∑ y, M.prob s a y • ψ y (π y)) (v : E) (s : S) (a : A) :
    inner ℝ (ψ s a) v =
      qValue (task M φ v) γ (policyValue (task M φ v) γ hM hγ0 hγ1 π) s a := by
  have hV : (fun y => inner ℝ (ψ y (π y)) v) = policyValue (task M φ v) γ hM hγ0 hγ1 π := by
    refine eq_policyValue_of_policyBellman_eq (M := task M φ v) hM hγ0 hγ1 π (funext fun y => ?_)
    simp only [policyBellman, qValue, task]
    rw [hψ y (π y), inner_add_left, real_inner_smul_left, sum_inner]
    simp only [real_inner_smul_left]
  rw [← hV, hψ s a, inner_add_left, real_inner_smul_left, sum_inner]
  simp only [real_inner_smul_left, qValue, task]

/-! ### Values of the tasks -/

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- Lowering a value estimate by a constant `c` lowers its Bellman image by `γ c`.
private lemma policyBellman_sub_const (hM : M.Stochastic) (φ : S → A → E) (v : E) (π : S → A)
    (V : S → ℝ) (c : ℝ) (s : S) :
    policyBellman (task M φ v) γ π (fun y => V y - c) s =
      policyBellman (task M φ v) γ π V s - γ * c := by
  simp only [policyBellman, qValue, task, mul_sub, sum_sub_distrib, ← sum_mul, hM.2, one_mul]
  ring

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- Changing the rewards by at most `δ` lowers the value of a policy by at most `δ / (1 - γ)`.
private lemma policyValue_task_ge (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (φ : S → A → E) (π : S → A) (v v' : E) {δ : ℝ}
    (hδ : ∀ s a, |inner ℝ (φ s a) (v - v')| ≤ δ) (s : S) :
    policyValue (task M φ v) γ hM hγ0 hγ1 π s - δ / (1 - γ) ≤
      policyValue (task M φ v') γ hM hγ0 hγ1 π s := by
  have hγ : 0 < 1 - γ := by linarith
  refine le_policyValue_of_le_policyBellman (M := task M φ v') hM hγ0 hγ1 π
    (V := fun y => policyValue (task M φ v) γ hM hγ0 hγ1 π y - δ / (1 - γ)) (fun y => ?_) s
  rw [policyBellman_sub_const hM]
  have hfix := congrFun (policyBellman_policyValue (M := task M φ v) hM hγ0 hγ1 π) y
  have hr : inner ℝ (φ y (π y)) v - inner ℝ (φ y (π y)) v' ≤ δ := by
    rw [← inner_sub_right]
    exact (le_abs_self _).trans (hδ y (π y))
  simp only [policyBellman, qValue, task] at hfix ⊢
  have hc : δ / (1 - γ) = δ + γ * (δ / (1 - γ)) := by field_simp; ring
  linarith

/-! ### The theorems -/

variable {ι : Type*}

/-- **The loss of transfer with successor features.** Let a finite Markov decision process have at
least one action and transition probabilities $P(y \mid s,a)$ nonnegative and summing to $1$ over
$y$, let $0 \le \gamma < 1$, and let $\phi$ map each state-action pair to a vector of a real inner
product space $E$. For $v \in E$, the task with weights $v$ has the rewards $r_v(s, a) = \langle
\phi(s, a), v \rangle$. For a deterministic stationary policy $\pi$, write $V_v^\pi$ for its value
in this task, $Q_v^\pi(s, a) = r_v(s, a) + \gamma \sum_y P(y \mid s, a) V_v^\pi(y)$ for its action
value, and $V_v^*$ for the optimal value of the task. The successor features of $\pi$ are
$\psi^\pi(s, a) = \phi(s, a) + \gamma \sum_y P(y \mid s, a) \sum_z (I - \gamma P_\pi)^{-1}(y, z)
\phi(z, \pi(z))$, where $P_\pi(y, z) = P(z \mid y, \pi(y))$. Then:

1. for every $\pi$:
   $\psi^\pi(s, a) = \phi(s, a) + \gamma \sum_y P(y \mid s, a) \psi^\pi(y, \pi(y))$ for all $s$
   and $a$; every function $\psi$ from state-action pairs to $E$ with this property equals
   $\psi^\pi$; and $\langle \psi^\pi(s, a), v \rangle = Q_v^\pi(s, a)$ for all $v$, $s$ and $a$;
2. let $\pi_i$, for $i$ in an arbitrary index set, be known policies, let $\tilde\psi_i$ be
   functions from state-action pairs to $E$ (estimates of their successor features), let $w \in E$
   be a new task, let $\varepsilon \in \mathbb{R}$, and let $\pi$ be a policy such that $|\langle
   \tilde\psi_i(s, a) - \psi^{\pi_i}(s, a), w \rangle| \le \varepsilon$ for all $i$, $s$ and $a$,
   and such that for every state $s$, every action $a$ and every known policy $i$, some known policy
   $i'$ has $\langle \tilde\psi_i(s, a), w \rangle \le \langle \tilde\psi_{i'}(s, \pi(s)), w
   \rangle$ (for a finite nonempty family: $\pi(s)$ maximizes $\max_i \langle \tilde\psi_i(s,
   \cdot),w\rangle$). Then for every known policy $j$ and every $D$ with $V_w^*(y) - V_w^{\pi_j}(y)
   \le D$ for all $y$, $V_w^*(s) - V_w^\pi(s) \le \gamma D + \frac{2\varepsilon}{1 - \gamma}$ for
   every state $s$;
3. under the assumptions of item 2, if the known policy $\pi_j$ is optimal for a task $w'$,
   $V_{w'}^{\pi_j} = V_{w'}^*$, and $|\langle \phi(s, a), w - w' \rangle| \le \delta$ for all $s$
   and $a$, then $V_w^*(s) - V_w^\pi(s) \le \frac{2(\gamma\delta + \varepsilon)}{1 - \gamma}$ for
   every state $s$.

Source: the successor-feature equation and value identity in item 1, the finite-family greedy rule
in item 2 and a related transfer bound for action values in terms of feature norms and task-weight
distances are from A. Barreto et al., *Successor Features for Transfer in Reinforcement Learning*,
NeurIPS 2017 (not read; unverified). Derived here: uniqueness in item 1, the state-value bound for
an arbitrary comparator and index type in item 2, and the state-value bound with $\gamma\delta$ for
a direct reward discrepancy in item 3. -/
theorem transfer_loss_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (φ : S → A → E) :
    (∀ π : S → A,
      (∀ s a, succFeatures M γ φ π s a =
        φ s a + γ • ∑ y, M.prob s a y • succFeatures M γ φ π y (π y)) ∧
      (∀ ψ : S → A → E, (∀ s a, ψ s a = φ s a + γ • ∑ y, M.prob s a y • ψ y (π y)) →
        ψ = succFeatures M γ φ π) ∧
      ∀ v s a, inner ℝ (succFeatures M γ φ π s a) v =
        qValue (task M φ v) γ (policyValue (task M φ v) γ hM hγ0 hγ1 π) s a) ∧
    ∀ (πs : ι → S → A) (ψt : ι → S → A → E) (w : E) (ε : ℝ) (π : S → A),
      (∀ i s a, |inner ℝ (ψt i s a - succFeatures M γ φ (πs i) s a) w| ≤ ε) →
      (∀ s a i, ∃ i', inner ℝ (ψt i s a) w ≤ inner ℝ (ψt i' s (π s)) w) →
      (∀ j D, (∀ y, optimalValue (task M φ w) γ hM hγ0 hγ1 y -
          policyValue (task M φ w) γ hM hγ0 hγ1 (πs j) y ≤ D) →
        ∀ s, optimalValue (task M φ w) γ hM hγ0 hγ1 s -
          policyValue (task M φ w) γ hM hγ0 hγ1 π s ≤ γ * D + 2 * ε / (1 - γ)) ∧
      (∀ j w' δ, policyValue (task M φ w') γ hM hγ0 hγ1 (πs j) =
          optimalValue (task M φ w') γ hM hγ0 hγ1 →
        (∀ s a, |inner ℝ (φ s a) (w - w')| ≤ δ) →
        ∀ s, optimalValue (task M φ w) γ hM hγ0 hγ1 s -
          policyValue (task M φ w) γ hM hγ0 hγ1 π s ≤ 2 * (γ * δ + ε) / (1 - γ)) := by
  have hγ : 0 < 1 - γ := by linarith
  have hsf := fun π => succFeatures_eq hM hγ0 hγ1 φ π
  have hin := fun π => inner_eq_qValue hM hγ0 hγ1 φ π _ (hsf π)
  refine ⟨fun π => ⟨hsf π, fun ψ hψ => ?_, hin π⟩, ?_⟩
  · funext s a
    have h1 := inner_eq_qValue hM hγ0 hγ1 φ π ψ hψ (ψ s a - succFeatures M γ φ π s a) s a
    have h2 := hin π (ψ s a - succFeatures M γ φ π s a) s a
    have h3 : inner ℝ (ψ s a - succFeatures M γ φ π s a) (ψ s a - succFeatures M γ φ π s a) =
        0 := by rw [inner_sub_left, h1, h2, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)
  intro πs ψt w ε π hε hπ
  set T := task M φ w with hT
  set Vs := optimalValue T γ hM hγ0 hγ1 with hVs
  set Vπ := policyValue T γ hM hγ0 hγ1 π with hVπ
  -- the bound with arbitrary known policies
  have item2 : ∀ j D, (∀ y, Vs y - policyValue T γ hM hγ0 hγ1 (πs j) y ≤ D) →
      ∀ s, Vs s - Vπ s ≤ γ * D + 2 * ε / (1 - γ) := by
    intro j D hD s
    have : Nonempty ι := ⟨j⟩
    set Vt := fun i => policyValue T γ hM hγ0 hγ1 (πs i) with hVt
    set V : S → ℝ := fun y => ⨆ i, Vt i y with hV
    have hbdd : ∀ y, BddAbove (Set.range fun i => Vt i y) := fun y =>
      ⟨Vs y, by rintro _ ⟨i, rfl⟩; exact policyValue_le_optimalValue (M := T) hM hγ0 hγ1 (πs i) y⟩
    have hle : ∀ i y, Vt i y ≤ V y := fun i y => le_ciSup (hbdd y) i
    -- the estimated values at `π(s)` dominate every action value up to `2ε`
    have hb : ∀ y i a, qValue T γ (Vt i) y a - 2 * ε ≤ policyBellman T γ π V y := by
      intro y i a
      obtain ⟨i', hi'⟩ := hπ y a i
      have e1 := hε i y a
      have e2 := hε i' y (π y)
      rw [inner_sub_left, hin] at e1 e2
      have e3 : qValue T γ (Vt i') y (π y) ≤ policyBellman T γ π V y :=
        qValue_mono (M := T) hM hγ0 (fun x => hle i' x) y (π y)
      rw [abs_le] at e1 e2
      linarith [e1.1, e2.2]
    have hc : ∀ y, V y ≤ policyBellman T γ π V y + 2 * ε := fun y => by
      refine ciSup_le fun i => ?_
      have hfix := congrFun (policyBellman_policyValue (M := T) hM hγ0 hγ1 (πs i)) y
      have := hb y i (πs i y)
      simp only [policyBellman] at hfix
      change Vt i y ≤ _
      linarith
    have hU : (fun y => V y - 2 * ε / (1 - γ)) ≤ Vπ := by
      refine le_policyValue_of_le_policyBellman (M := T) hM hγ0 hγ1 π fun y => ?_
      rw [policyBellman_sub_const hM]
      have h2 : 2 * ε / (1 - γ) = 2 * ε + γ * (2 * ε / (1 - γ)) := by field_simp; ring
      linarith [hc y]
    have he : policyBellman T γ π V s - γ * (2 * ε / (1 - γ)) ≤ Vπ s := by
      have hfix : policyBellman T γ π Vπ s = Vπ s :=
        congrFun (policyBellman_policyValue (M := T) hM hγ0 hγ1 π) s
      calc policyBellman T γ π V s - γ * (2 * ε / (1 - γ))
          = policyBellman T γ π (fun y => V y - 2 * ε / (1 - γ)) s :=
            (policyBellman_sub_const hM φ w π V _ s).symm
        _ ≤ policyBellman T γ π Vπ s := policyBellman_mono (M := T) hM hγ0 π hU s
        _ = Vπ s := hfix
    -- the optimal value against the action values of the known policy `j`
    set a := greedy T γ Vs s
    have hstar : Vs s = qValue T γ Vs s a := by
      rw [qValue_greedy]
      exact (congrFun (bellman_optimalValue (M := T) hM hγ0 hγ1) s).symm
    have hf : Vs s - qValue T γ (Vt j) s a ≤ γ * D := by
      rw [hstar]
      simp only [qValue, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ hγ0
      calc ∑ y, M.prob s a y * (Vs y - Vt j y) ≤ ∑ y, M.prob s a y * D :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hD y) (hM.1 s a y)
        _ = D := by rw [← sum_mul, hM.2, one_mul]
    have hb' := hb s j a
    have h2 : 2 * ε / (1 - γ) = 2 * ε + γ * (2 * ε / (1 - γ)) := by field_simp; ring
    linarith
  refine ⟨item2, fun j w' δ hopt hδ s => ?_⟩
  -- with an optimal known policy, its loss in the new task is at most `2δ / (1 - γ)`
  have hδ' : ∀ s a, |inner ℝ (φ s a) (w' - w)| ≤ δ := fun s a => by
    rw [← neg_sub, inner_neg_right, abs_neg]
    exact hδ s a
  have hD : ∀ y, Vs y - policyValue T γ hM hγ0 hγ1 (πs j) y ≤ 2 * δ / (1 - γ) := by
    intro y
    set g := greedy T γ Vs
    have hg : policyValue T γ hM hγ0 hγ1 g = Vs := policyValue_greedy (M := T) hM hγ0 hγ1
    have e1 := policyValue_task_ge hM hγ0 hγ1 φ (πs j) w' w hδ' y
    have e2 := policyValue_task_ge hM hγ0 hγ1 φ g w w' hδ y
    have e3 := policyValue_le_optimalValue (M := task M φ w') hM hγ0 hγ1 g y
    rw [hopt] at e1
    rw [hg] at e2
    have h2 : 2 * δ / (1 - γ) = δ / (1 - γ) + δ / (1 - γ) := by ring
    linarith
  have := item2 j _ hD s
  have h3 : γ * (2 * δ / (1 - γ)) + 2 * ε / (1 - γ) = 2 * (γ * δ + ε) / (1 - γ) := by
    field_simp
  linarith

/-! ### The loss cannot be smaller -/

-- The next state of the example: from `0`, the action `true` leads to `1` and `false` to `2`;
-- the states `1` and `2` are absorbing.
private def exNext (s : Fin 3) (a : Bool) : Fin 3 := if s = 0 then (if a then 1 else 2) else s

-- The transitions of the example (its rewards are not used).
private def exMDP : MDP (Fin 3) Bool ℝ :=
  ⟨fun _ _ => 0, fun s a y => if y = exNext s a then 1 else 0⟩

-- The features of the example: `0` at the state `0`, `±δ` at the state `1` and `-δ` at `2`.
private def exFeatures (δ : ℝ) (s : Fin 3) (a : Bool) : ℝ :=
  if s = 0 then 0 else if s = 1 then (if a then δ else -δ) else -δ

private lemma exMDP_stochastic : exMDP.Stochastic :=
  ⟨fun s a y => by simp only [exMDP]; split_ifs <;> norm_num, fun s a => by simp [exMDP]⟩

private lemma real_inner_eq (x y : ℝ) : inner ℝ x y = x * y := by
  simp [RCLike.inner_apply, mul_comm]

-- The action values in the example.
private lemma qValue_ex (δ v γ : ℝ) (V : Fin 3 → ℝ) (s : Fin 3) (a : Bool) :
    qValue (task exMDP (exFeatures δ) v) γ V s a = exFeatures δ s a * v + γ * V (exNext s a) := by
  simp only [qValue, task, exMDP, real_inner_eq, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

/-- **The loss of transfer can equal the bound.** Let $0 \le \gamma < 1$ and $\delta \ge 0$. There
are a Markov decision process with the states $0$, $1$ and $2$, two actions and transition
probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$ over $y$, real features
$\phi(s, a)$, real weights $w_1$ of a known task and $w$ of a new task, and two deterministic
stationary policies $\pi_1$ and $\pi$, with the following properties. For a weight $v$, the task
with weight $v$ has the rewards $r_v(s, a) = \phi(s, a) v$; $V_v^\rho$ is the value of a policy
$\rho$ in this task with the discount $\gamma$ and $V_v^*$ its optimal value. The successor
features $\psi^{\pi_1}$ of $\pi_1$ are the solution of
$\psi(s, a) = \phi(s, a) + \gamma \sum_y P(y \mid s, a) \psi(y, \pi_1(y))$.

1. $\pi_1$ is optimal for the known task: $V_{w_1}^{\pi_1} = V_{w_1}^*$.
2. $|\phi(s, a)(w - w_1)| \le \delta$ for all $s$ and $a$, with equality for some $s$ and $a$.
3. $\pi$ is greedy for the exact successor features of $\pi_1$:
   $\psi^{\pi_1}(s, a) w \le \psi^{\pi_1}(s, \pi(s)) w$ for all $s$ and $a$.
4. $V_w^*(0) - V_w^\pi(0) = \frac{2\gamma\delta}{1 - \gamma}$.

Source: derived here. -/
theorem exists_transfer_loss_eq {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ : 0 ≤ δ) :
    ∃ (M : MDP (Fin 3) Bool ℝ) (hM : M.Stochastic) (φ : Fin 3 → Bool → ℝ) (w₁ w : ℝ)
      (π₁ π : Fin 3 → Bool),
      policyValue (task M φ w₁) γ hM hγ0 hγ1 π₁ = optimalValue (task M φ w₁) γ hM hγ0 hγ1 ∧
      (∀ s a, |inner ℝ (φ s a) (w - w₁)| ≤ δ) ∧ (∃ s a, |inner ℝ (φ s a) (w - w₁)| = δ) ∧
      (∀ s a, inner ℝ (succFeatures M γ φ π₁ s a) w ≤
        inner ℝ (succFeatures M γ φ π₁ s (π s)) w) ∧
      optimalValue (task M φ w) γ hM hγ0 hγ1 0 - policyValue (task M φ w) γ hM hγ0 hγ1 π 0 =
        2 * γ * δ / (1 - γ) := by
  have hγ : 0 < 1 - γ := by linarith
  have hM := exMDP_stochastic
  refine ⟨exMDP, hM, exFeatures δ, 0, 1, fun _ => false, fun s => decide (s = 1), ?_, ?_,
    ⟨1, true, ?_⟩, ?_, ?_⟩
  · -- with the weights `0` every reward is `0`, so every value is `0`
    have hp : (0 : Fin 3 → ℝ) =
        policyValue (task exMDP (exFeatures δ) 0) γ hM hγ0 hγ1 fun _ => false :=
      eq_policyValue_of_policyBellman_eq (M := task exMDP (exFeatures δ) 0) hM hγ0 hγ1 _
        (funext fun s => by simp [policyBellman, qValue_ex])
    have ho : (0 : Fin 3 → ℝ) = optimalValue (task exMDP (exFeatures δ) 0) γ hM hγ0 hγ1 :=
      eq_optimalValue_of_bellman_eq (M := task exMDP (exFeatures δ) 0) hM hγ0 hγ1
        (funext fun s => by simp [bellman, qValue_ex])
    rw [← hp, ← ho]
  · intro s a
    rw [real_inner_eq, sub_zero, mul_one]
    fin_cases s <;> cases a <;> simp [exFeatures, abs_of_nonneg hδ, hδ]
  · simp [exFeatures, abs_of_nonneg hδ]
  · -- the values of `π₁` at the states `1` and `2` are equal
    have hfix := fun s => congrFun (policyBellman_policyValue
      (M := task exMDP (exFeatures δ) 1) hM hγ0 hγ1 fun _ => false) s
    have h1 := hfix 1
    have h2 := hfix 2
    simp only [policyBellman, qValue_ex, exFeatures, exNext] at h1 h2
    norm_num at h1 h2
    set V₁ := policyValue (task exMDP (exFeatures δ) 1) γ hM hγ0 hγ1 fun _ => false
    have h12 : V₁ 1 = V₁ 2 := by
      have e1 : (1 - γ) * V₁ 1 = -δ := by linarith
      have e2 : (1 - γ) * V₁ 2 = -δ := by linarith
      exact mul_left_cancel₀ hγ.ne' (e1.trans e2.symm)
    intro s a
    rw [inner_eq_qValue hM hγ0 hγ1 _ _ _ (succFeatures_eq hM hγ0 hγ1 _ _),
      inner_eq_qValue hM hγ0 hγ1 _ _ _ (succFeatures_eq hM hγ0 hγ1 _ _), qValue_ex, qValue_ex]
    fin_cases s <;> cases a <;> simp [exFeatures, exNext] <;> linarith
  · -- the values of `π` and the optimal values of the new task
    have hfix := fun s => congrFun (policyBellman_policyValue
      (M := task exMDP (exFeatures δ) 1) hM hγ0 hγ1 fun s => decide (s = 1)) s
    have h0 := hfix 0
    have h2 := hfix 2
    simp only [policyBellman, qValue_ex, exFeatures, exNext] at h0 h2
    norm_num at h0 h2
    set Vp := policyValue (task exMDP (exFeatures δ) 1) γ hM hγ0 hγ1 fun s => decide (s = 1)
    set c := δ / (1 - γ) with hcdef
    have hc : (1 - γ) * c = δ := by rw [hcdef]; field_simp
    have hc0 : 0 ≤ c := div_nonneg hδ hγ.le
    have hγc : 0 ≤ γ * c := mul_nonneg hγ0 hc0
    have hp2 : Vp 2 = -c := by
      have e : (1 - γ) * Vp 2 = (1 - γ) * -c := by linarith
      exact mul_left_cancel₀ hγ.ne' e
    have hp0 : Vp 0 = -(γ * c) := by
      rw [← h0, hp2]
      ring
    set W : Fin 3 → ℝ := ![γ * c, c, -c] with hW
    have hbell : bellman (task exMDP (exFeatures δ) 1) γ W = W := by
      funext s
      have hq : ∀ a, qValue (task exMDP (exFeatures δ) 1) γ W s a ≤ W s := fun a => by
        rw [qValue_ex]
        fin_cases s <;> cases a <;> simp [W, exFeatures, exNext] <;> linarith
      have hq' : ∃ a, qValue (task exMDP (exFeatures δ) 1) γ W s a = W s := by
        refine ⟨decide (s = 1) || decide (s = 0), ?_⟩
        rw [qValue_ex]
        fin_cases s <;> simp [W, exFeatures, exNext] <;> linarith
      obtain ⟨a, ha⟩ := hq'
      exact le_antisymm (Finset.sup'_le _ _ fun b _ => hq b)
        (ha ▸ Finset.le_sup' (qValue (task exMDP (exFeatures δ) 1) γ W s) (Finset.mem_univ a))
    have hopt : W = optimalValue (task exMDP (exFeatures δ) 1) γ hM hγ0 hγ1 :=
      eq_optimalValue_of_bellman_eq (M := task exMDP (exFeatures δ) 1) hM hγ0 hγ1 hbell
    rw [← hopt, hp0, hcdef]
    simp only [W, Matrix.cons_val_zero]
    ring

end Cslib.Algorithms.Lean.MarkovDecision.SuccessorFeatures
