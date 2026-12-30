/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import Mathlib.Analysis.Convex.Function

/-! # The Lagrangian relaxation of weakly coupled decision processes

A weakly coupled decision process is a family of finite discounted decision processes, the arms,
on the same finite sets of states and actions, each with its own rewards and transitions, coupled
only by a budget: each action `a` of arm `i` costs `c_i(a)`, and the total cost of the actions
taken at each time is at most `b`. The arms move independently given the actions. A restless
bandit is the case of two actions, rest and play, with costs `0` and `1`: at most `b` arms are
played, and every arm moves whether it is played or not.

The joint process (`jointMDP`) has `|S|^n` states for `n` arms. Pricing the budget at `λ ≥ 0` per
unit of cost separates the arms: arm `i` alone with reward `r_i - λ c_i` (`relaxedMDP`) has an
optimal value `W_i^λ`, and the Lagrangian bound (`lagrangianBound`) is
`L^λ(s) = λ b / (1 - γ) + ∑ i W_i^λ(s_i)`. It needs one process per arm and one number `λ`.

* `weaklyCoupled_lagrangian_bound`: when some joint action respects the budget, the optimal value of
  the joint process is at most `L^λ` for every `λ ≥ 0`; `λ ↦ L^λ(s)` is convex; and if stationary
  policies of the arms, optimal at the price `λ`, together respect the budget at every joint state
  (with equality when `λ > 0`), the joint policy they define is optimal and the bound is attained.

The bound need not be attained: for two arms that are ready at the first time only, with budget `1`
and `γ = 1/2`, the optimal value is `1` and the bound is at least `2` for every price (a test).
Nothing is said here about the size of the gap in general.

The proof uses the least supersolution property of the optimal value
(`DiscountedLP.isLeast_primalFeasible`). For an admissible joint action `a`, the marginals of the
product law give that the joint action value of `L^λ` at `(s, a)` is
`∑ i Q_i^λ(s_i, a_i) + λ ∑ i c_i(a_i) + γ λ b / (1 - γ)`, where `Q_i^λ` are the action values of the
relaxed arms for `W_i^λ`; this is at most `∑ i W_i^λ(s_i) + λ b + γ λ b / (1 - γ) = L^λ(s)`. For
convexity, a convex combination of `W_i^λ` and `W_i^{λ'}` is a supersolution of arm `i` at the
mixed price. For the certificate, the same computation holds with equalities for the joint policy.

## References

* P. Whittle, *Restless Bandits: Activity Allocation in a Changing World*, Journal of Applied
  Probability 25A, 1988 (not read; unverified).
* D. Adelman and A. J. Mersereau, *Relaxations of Weakly Coupled Stochastic Dynamic Programs*,
  Operations Research 56, 2008, Section 2.3 (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.WeaklyCoupled

variable {ι S A : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype A]

/-! ### The joint process and the relaxation -/

/-- **Joint actions of arms that respect a budget.** For a finite set $I$ of arms, a set $A$ of
actions, costs $c_i(a) \in \mathbb R$ and a budget $b \in \mathbb R$, the maps $a : I \to A$ with
$\sum_{i \in I} c_i(a_i) \le b$. The set may be empty.

Source: introduced here as notation. -/
abbrev JointAction (c : ι → A → ℝ) (b : ℝ) := {a : ι → A // ∑ i, c i (a i) ≤ b}

/-- **Joint process of arms coupled by a budget.** Let $I$ be a finite set of arms, $S$ a finite set
of states and $A$ a finite set of actions; arm $i$ is a process with real rewards $r_i(s, a)$ and
real transition weights $P_i(s' \mid s, a)$, and action $a$ of arm $i$ costs $c_i(a) \in \mathbb R$.
For a budget $b$, the joint process has the states $s : I \to S$, the actions $a : I \to A$ with
$\sum_i c_i(a_i) \le b$, the reward $\sum_i r_i(s_i, a_i)$ and the transition weights $\prod_i
P_i(s'_i \mid s_i, a_i)$. If each arm’s transition weights are probabilities, the product describes
independent moves given the actions.

Source: weakly coupled decision processes with a linking budget of this kind are studied by D.
Adelman and A. J. Mersereau, *Relaxations of Weakly Coupled Stochastic Dynamic Programs*, Operations
Research 56, 2008 (not read; unverified); restless bandits, the case of two actions with costs $0$
and $1$, are from P. Whittle, *Restless Bandits: Activity Allocation in a Changing World*, Journal
of Applied Probability 25A, 1988 (not read; unverified). -/
noncomputable def jointMDP (M : ι → MDP S A ℝ) (c : ι → A → ℝ) (b : ℝ) :
    MDP (ι → S) (JointAction c b) ℝ where
  reward s a := ∑ i, (M i).reward (s i) (a.1 i)
  prob s a s' := ∏ i, (M i).prob (s i) (a.1 i) (s' i)

/-- **Arm alone with a priced budget.** Let $I$ be a finite set of arms, $S$ a finite set of states
and $A$ a finite set of actions; arm $i$ is a process with real rewards $r_i(s, a)$ and real
transition weights $P_i(s' \mid s, a)$, and action $a$ of arm $i$ costs $c_i(a) \in \mathbb R$. For
an arm $i$ and a price $\lambda \in \mathbb R$, the process with the states, actions and transition
weights of arm $i$ and the reward $r_i(s, a) - \lambda c_i(a)$.

Source: the single-arm processes of the Lagrangian relaxation, in which the budget is priced at
$\lambda$ per unit of cost; for restless bandits this is the relaxation of P. Whittle, *Restless
Bandits: Activity Allocation in a Changing World*, Journal of Applied Probability 25A, 1988 (not
read; unverified). -/
def relaxedMDP (M : ι → MDP S A ℝ) (c : ι → A → ℝ) (i : ι) (lam : ℝ) : MDP S A ℝ :=
  ⟨fun s a ↦ (M i).reward s a - lam * c i a, (M i).prob⟩

variable {M : ι → MDP S A ℝ} {c : ι → A → ℝ} {b γ : ℝ}

omit [Fintype A] in
/-- **The joint process of arms with transition probabilities has transition probabilities.** Let
$I$ be a finite set of arms, $S$ a finite set of states and $A$ a finite set of actions; arm $i$ is
a process with real rewards $r_i(s, a)$ and real transition weights $P_i(s' \mid s, a)$, and action
$a$ of arm $i$ costs $c_i(a) \in \mathbb R$. If, for every arm $i$, state $s$ and action $a$, the
weights $P_i(s' \mid s, a)$ are nonnegative and sum to one over $s'$, then for every budget $b$,
joint state $s$ and joint action $a$ with $\sum_i c_i(a_i) \le b$ the weights $\prod_i P_i(s'_i \mid
s_i, a_i)$ are nonnegative and sum to one over the joint states $s'$.

Source: derived here. -/
theorem jointMDP_stochastic (hM : ∀ i, (M i).Stochastic) : (jointMDP M c b).Stochastic := by
  classical
  refine ⟨fun s a s' ↦ prod_nonneg fun i _ ↦ (hM i).1 _ _ _, fun s a ↦ ?_⟩
  simp only [jointMDP]
  rw [← Fintype.prod_sum (fun i y ↦ (M i).prob (s i) (a.1 i) y)]
  exact prod_eq_one fun i _ ↦ (hM i).2 _ _

omit [Fintype ι] [DecidableEq ι] [Fintype A] in
/-- **An arm with a priced budget has transition probabilities.** Let $I$ be a finite set of arms,
$S$ a finite set of states and $A$ a finite set of actions; arm $i$ is a process with real rewards
$r_i(s, a)$ and real transition weights $P_i(s' \mid s, a)$, and action $a$ of arm $i$ costs $c_i(a)
\in \mathbb R$. If, for every arm, state and action, the weights $P_i(s' \mid s, a)$ are nonnegative
and sum to one over $s'$, then for every arm $i$ and price $\lambda$ the process with the reward
$r_i - \lambda c_i$ and the transition weights of arm $i$ has the same property.

Source: derived here. -/
theorem relaxedMDP_stochastic (c : ι → A → ℝ) (hM : ∀ i, (M i).Stochastic) (i : ι) (lam : ℝ) :
    (relaxedMDP M c i lam).Stochastic :=
  hM i

variable [Nonempty A]

/-- **Lagrangian bound of arms coupled by a budget.** Let $I$ be a finite set of arms, $S$ a finite
set of states and $A$ a nonempty finite set of actions; arm $i$ is a process with real rewards
$r_i(s, a)$ and real transition weights $P_i(s' \mid s, a)$, and action $a$ of arm $i$ costs $c_i(a)
\in \mathbb R$. Assume that every $P_i(\cdot \mid s, a)$ is nonnegative and sums to one, let $0 \le
\gamma < 1$, a budget $b$ and a price $\lambda$ be real, and let $W_i^\lambda$ be the optimal value,
with discount $\gamma$, of arm $i$ alone with the reward $r_i - \lambda c_i$. For a joint state $s :
I \to S$, $L^\lambda(s) = \lambda b / (1 - \gamma) + \sum_i W_i^\lambda(s_i)$.

Source: the bound of the Lagrangian relaxation, with its decomposition into one value per arm, of D.
Adelman and A. J. Mersereau, *Relaxations of Weakly Coupled Stochastic Dynamic Programs*, Operations
Research 56, 2008, Section 2.3 (not read; unverified), for weakly coupled processes, and of P.
Whittle, *Restless Bandits: Activity Allocation in a Changing World*, Journal of Applied Probability
25A, 1988 (not read; unverified), for restless bandits. -/
noncomputable def lagrangianBound (M : ι → MDP S A ℝ) (c : ι → A → ℝ)
    (hM : ∀ i, (M i).Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (b lam : ℝ) (s : ι → S) : ℝ :=
  lam * b / (1 - γ) +
    ∑ i, optimalValue (relaxedMDP M c i lam) γ (relaxedMDP_stochastic c hM i lam) hγ0 hγ1 (s i)

/-! ### The action values of the bound -/

omit [Nonempty A] in
-- Marginals of the product law: `∑ s', ∏ j P_j(s'_j) f(s'_i) = ∑ y, P_i(y) f(y)`.
private theorem sum_prod_mul (P : ι → S → ℝ) (hP : ∀ j, ∑ y, P j y = 1) (i : ι) (f : S → ℝ) :
    ∑ s' : ι → S, (∏ j, P j (s' j)) * f (s' i) = ∑ y, P i y * f y := by
  classical
  have h := Fintype.prod_sum (fun j (y : S) ↦ P j y * if j = i then f y else 1)
  have hl : ∀ s' : ι → S, ∏ j, (P j (s' j) * if j = i then f (s' j) else 1) =
      (∏ j, P j (s' j)) * f (s' i) := fun s' ↦ by
    rw [prod_mul_distrib, prod_ite_eq' univ i]
    simp
  have hr : ∏ j, ∑ y, (P j y * if j = i then f y else 1) = ∑ y, P i y * f y := by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    rw [prod_eq_one fun j hj ↦ by simp [ne_of_mem_erase hj, hP j], mul_one]
    simp
  rw [← hr, h]
  exact sum_congr rfl fun s' _ ↦ (hl s').symm

omit [Fintype A] [Nonempty A] in
-- The joint action value of `λ b / (1 - γ) + ∑ i V_i(s_i)` is
-- `∑ i Q_i^λ(s_i, a_i) + λ ∑ i c_i(a_i) + γ λ b / (1 - γ)`, with `Q_i^λ` the action values of the
-- relaxed arms.
private theorem qValue_joint (hM : ∀ i, (M i).Stochastic) (lam : ℝ) (V : ι → S → ℝ)
    (s : ι → S) (a : JointAction c b) :
    qValue (jointMDP M c b) γ (fun s' ↦ lam * b / (1 - γ) + ∑ i, V i (s' i)) s a =
      ∑ i, qValue (relaxedMDP M c i lam) γ (V i) (s i) (a.1 i) + lam * ∑ i, c i (a.1 i) +
        γ * (lam * b / (1 - γ)) := by
  have h1 := (jointMDP_stochastic (c := c) (b := b) hM).2 s a
  simp only [qValue, jointMDP, relaxedMDP] at h1 ⊢
  rw [show ∑ s' : ι → S, (∏ i, (M i).prob (s i) (a.1 i) (s' i)) *
      (lam * b / (1 - γ) + ∑ i, V i (s' i)) =
      lam * b / (1 - γ) + ∑ i, ∑ y, (M i).prob (s i) (a.1 i) y * V i y by
    simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_prod_mul (fun j y ↦ (M j).prob (s j) (a.1 j) y) (fun j ↦ (hM j).2 _ _) i (V i)]]
  simp only [mul_add, sum_add_distrib, mul_sum, sum_sub_distrib]
  ring

/-! ### The theorem -/

variable (hM : ∀ i, (M i).Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- `λ b + γ λ b / (1 - γ) = λ b / (1 - γ)`.
private theorem add_div_one_sub (hγ1 : γ < 1) (x : ℝ) : x + γ * (x / (1 - γ)) = x / (1 - γ) := by
  have : 1 - γ ≠ 0 := by linarith
  field_simp
  ring

/-- **For weakly coupled finite decision processes with transition probabilities, $0 \le \gamma < 1$
and a budget that some joint action respects, the Lagrangian relaxation at a price $\lambda \ge 0$
bounds the optimal value, is convex in the price, and is attained when relaxed optimal policies
respect the budget, with equality if $\lambda > 0$.** Let finitely many arms $i$ be finite
discounted decision processes on common finite sets $S$ of states and $A$ of actions ($A$ nonempty),
with rewards $r_i$ and transition laws $P_i$, let $c_i(a)$ be the cost of action $a$ for arm $i$,
$b$ a budget and $0 \le \gamma < 1$ a discount. The joint process has the states $s = (s_i)_i$, the
actions $a = (a_i)_i$ with $\sum_i c_i(a_i) \le b$ (assumed to exist), the reward $\sum_i r_i(s_i,
a_i)$ and independent moves $\prod_i P_i(s'_i \mid s_i, a_i)$; let $V^*$ be its optimal value. (In a
restless bandit the actions are rest and play, with costs $0$ and $1$: at most $b$ arms are played
at each time, and every arm moves, played or not.) For a price $\lambda$ let $W_i^\lambda$ be the
optimal value of arm $i$ alone with the reward $r_i - \lambda c_i$, and $L^\lambda(s) = \lambda b /
(1 - \gamma) + \sum_i W_i^\lambda(s_i)$.

1. $V^*(s) \le L^\lambda(s)$ for every $\lambda \ge 0$ and every joint state $s$.
2. For every joint state $s$, $\lambda \mapsto L^\lambda(s)$ is convex on $\mathbb{R}$.
3. Let $\lambda \ge 0$ and let $d_i : S \to A$ be a stationary policy that is optimal for arm $i$
   alone with the reward $r_i - \lambda c_i$. If $\sum_i c_i(d_i(s_i)) \le b$ at every joint state
   $s$, with equality when $\lambda > 0$, then the joint policy $s \mapsto (d_i(s_i))_i$ is optimal
   for the joint process and $V^* = L^\lambda$.

The costs may have any sign.

Source: items 1 and 2, with the decomposition $L^\lambda = \lambda b/(1 - \gamma) + \sum_i
W_i^\lambda$, are the results on the Lagrangian relaxation of D. Adelman and A. J. Mersereau,
*Relaxations of Weakly Coupled Stochastic Dynamic Programs*, Operations Research 56, 2008, Section
2.3 (not read; unverified). For restless bandits the relaxation is that of P. Whittle, *Restless
Bandits: Activity Allocation in a Changing World*, Journal of Applied Probability 25A, 1988 (not
read; unverified), who prices the activity constraint by one Lagrange multiplier and splits the
problem into one problem per arm, whose values bound the optimal value from above. Derived here:
item 3, complementary slackness written for these values, with its proof. -/
theorem weaklyCoupled_lagrangian_bound [Nonempty (JointAction c b)] :
    (∀ lam, 0 ≤ lam → ∀ s, optimalValue (jointMDP M c b) γ (jointMDP_stochastic hM) hγ0 hγ1 s ≤
      lagrangianBound M c hM hγ0 hγ1 b lam s) ∧
    (∀ s, ConvexOn ℝ Set.univ fun lam ↦ lagrangianBound M c hM hγ0 hγ1 b lam s) ∧
    (∀ lam, 0 ≤ lam → ∀ d : ι → S → A,
      (∀ i, policyValue (relaxedMDP M c i lam) γ (relaxedMDP_stochastic c hM i lam) hγ0 hγ1 (d i) =
        optimalValue (relaxedMDP M c i lam) γ (relaxedMDP_stochastic c hM i lam) hγ0 hγ1) →
      ∀ hd : ∀ s : ι → S, ∑ i, c i (d i (s i)) ≤ b,
      (0 < lam → ∀ s : ι → S, ∑ i, c i (d i (s i)) = b) →
        policyValue (jointMDP M c b) γ (jointMDP_stochastic hM) hγ0 hγ1
            (fun s ↦ ⟨fun i ↦ d i (s i), hd s⟩) =
          optimalValue (jointMDP M c b) γ (jointMDP_stochastic hM) hγ0 hγ1 ∧
        optimalValue (jointMDP M c b) γ (jointMDP_stochastic hM) hγ0 hγ1 =
          lagrangianBound M c hM hγ0 hγ1 b lam) := by
  set W : ℝ → ι → S → ℝ := fun lam i ↦
    optimalValue (relaxedMDP M c i lam) γ (relaxedMDP_stochastic c hM i lam) hγ0 hγ1
  have hL : ∀ lam, lagrangianBound M c hM hγ0 hγ1 b lam =
      fun s ↦ lam * b / (1 - γ) + ∑ i, W lam i (s i) := fun lam ↦ rfl
  -- Item 1: the bound is a supersolution of the joint optimality equation.
  have item1 : ∀ lam, 0 ≤ lam → ∀ s, optimalValue (jointMDP M c b) γ (jointMDP_stochastic hM)
      hγ0 hγ1 s ≤ lagrangianBound M c hM hγ0 hγ1 b lam s := by
    intro lam hlam
    refine (DiscountedLP.isLeast_primalFeasible (jointMDP_stochastic hM) hγ0 hγ1).2 ?_
    intro s a
    rw [hL, qValue_joint hM lam (W lam) s a]
    have h1 : ∑ i, qValue (relaxedMDP M c i lam) γ (W lam i) (s i) (a.1 i) ≤
        ∑ i, W lam i (s i) :=
      sum_le_sum fun i _ ↦ (DiscountedLP.isLeast_primalFeasible
        (relaxedMDP_stochastic c hM i lam) hγ0 hγ1).1 (s i) (a.1 i)
    have h2 : lam * ∑ i, c i (a.1 i) ≤ lam * b := mul_le_mul_of_nonneg_left a.2 hlam
    have h3 := add_div_one_sub hγ1 (lam * b)
    linarith
  refine ⟨item1, fun s ↦ ?_, fun lam hlam d hopt hd hdeq ↦ ?_⟩
  · -- Item 2: a convex combination of relaxed values is a supersolution at the mixed price.
    have hW : ∀ i y l₁ l₂ θ₁ θ₂, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
        W (θ₁ * l₁ + θ₂ * l₂) i y ≤ θ₁ * W l₁ i y + θ₂ * W l₂ i y := by
      intro i y l₁ l₂ θ₁ θ₂ hθ₁ hθ₂ hθ
      have hsup : DiscountedLP.PrimalFeasible (relaxedMDP M c i (θ₁ * l₁ + θ₂ * l₂)) γ
          (fun y ↦ θ₁ * W l₁ i y + θ₂ * W l₂ i y) := by
        intro z a
        have e1 := (DiscountedLP.isLeast_primalFeasible
          (relaxedMDP_stochastic c hM i l₁) hγ0 hγ1).1 z a
        have e2 := (DiscountedLP.isLeast_primalFeasible
          (relaxedMDP_stochastic c hM i l₂) hγ0 hγ1).1 z a
        have hs : ∑ y, (M i).prob z a y * (θ₁ * W l₁ i y + θ₂ * W l₂ i y) =
            θ₁ * ∑ y, (M i).prob z a y * W l₁ i y + θ₂ * ∑ y, (M i).prob z a y * W l₂ i y := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun y _ ↦ by ring
        have hq : qValue (relaxedMDP M c i (θ₁ * l₁ + θ₂ * l₂)) γ
            (fun y ↦ θ₁ * W l₁ i y + θ₂ * W l₂ i y) z a =
            θ₁ * qValue (relaxedMDP M c i l₁) γ (W l₁ i) z a +
              θ₂ * qValue (relaxedMDP M c i l₂) γ (W l₂ i) z a := by
          simp only [qValue, relaxedMDP]
          rw [hs]
          linear_combination (-(M i).reward z a) * hθ
        rw [hq]
        exact add_le_add (mul_le_mul_of_nonneg_left e1 hθ₁) (mul_le_mul_of_nonneg_left e2 hθ₂)
      exact (DiscountedLP.isLeast_primalFeasible (relaxedMDP_stochastic c hM i _) hγ0 hγ1).2
        hsup y
    refine ⟨convex_univ, fun l₁ _ l₂ _ θ₁ θ₂ hθ₁ hθ₂ hθ ↦ ?_⟩
    simp only [hL, smul_eq_mul]
    have hsum : ∑ i, W (θ₁ * l₁ + θ₂ * l₂) i (s i) ≤
        θ₁ * ∑ i, W l₁ i (s i) + θ₂ * ∑ i, W l₂ i (s i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ ↦ hW i (s i) l₁ l₂ θ₁ θ₂ hθ₁ hθ₂ hθ
    have hlin : (θ₁ * l₁ + θ₂ * l₂) * b / (1 - γ) =
        θ₁ * (l₁ * b / (1 - γ)) + θ₂ * (l₂ * b / (1 - γ)) := by ring
    rw [hlin]
    linarith
  · -- Item 3: the bound solves the equation of the joint policy.
    set pol : (ι → S) → JointAction c b := fun x ↦ ⟨fun i ↦ d i (x i), hd x⟩ with hpol
    have hgreedy : ∀ i y, qValue (relaxedMDP M c i lam) γ (W lam i) y (d i y) = W lam i y := by
      intro i y
      have h := congrFun (policyBellman_policyValue (relaxedMDP_stochastic c hM i lam) hγ0 hγ1
        (d i)) y
      rw [hopt i] at h
      exact h
    have hfix : policyBellman (jointMDP M c b) γ pol (lagrangianBound M c hM hγ0 hγ1 b lam) =
        lagrangianBound M c hM hγ0 hγ1 b lam := by
      funext s
      rw [policyBellman, hL, qValue_joint hM lam (W lam) s (pol s)]
      simp only [hpol, hgreedy]
      have hc : lam * ∑ i, c i (d i (s i)) = lam * b := by
        rcases hlam.lt_or_eq with h | h
        · rw [hdeq h s]
        · rw [← h, zero_mul, zero_mul]
      rw [hc, add_assoc, add_div_one_sub hγ1]
      ring
    have hpv := eq_policyValue_of_policyBellman_eq (jointMDP_stochastic hM) hγ0 hγ1 pol hfix
    have hle := policyValue_le_optimalValue (jointMDP_stochastic hM) hγ0 hγ1 pol
    have hge := item1 lam hlam
    have heq : optimalValue (jointMDP M c b) γ (jointMDP_stochastic hM) hγ0 hγ1 =
        lagrangianBound M c hM hγ0 hγ1 b lam := by
      funext s
      refine le_antisymm (hge s) ?_
      rw [hpv]
      exact hle s
    exact ⟨by rw [heq, hpv], heq⟩

end Cslib.Algorithms.Lean.MarkovDecision.WeaklyCoupled
