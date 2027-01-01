/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Policies that recommend near-optimal actions are near-optimal

A planner that recommends at every state an action whose optimal action value is within
$\varepsilon$ of the optimal value defines a policy. How far from optimal is that policy? For a set
$X$ of states, actions $A$, a transition function $f : X \times A \to X$, rewards
$r : X \times A \to [0, 1]$ and $0 \le \gamma < 1$, let
$V^\pi(y) = \sum_{t \ge 0} \gamma^t r(y_t, \pi(y_t))$ be the return of a policy $\pi : X \to A$ from
$y$, along $y_0 = y$ and $y_{t+1} = f(y_t, \pi(y_t))$, let $V^*(y) = \sup_\pi V^\pi(y)$ over all
policies, and let $Q^*(y, a) = r(y, a) + \gamma V^*(f(y, a))$. If
$Q^*(y, \pi(y)) \ge V^*(y) - \varepsilon$ at every state $y$, then
$V^*(y) - V^\pi(y) \le \varepsilon / (1 - \gamma)$ at every state $y$.

**Setting.** The set of states may be infinite. The statement holds for every real $\varepsilon$ and
every type of actions; the planning setting has $\varepsilon \ge 0$ and finitely many actions, at
least one.

* `stateSeq`, `policyReturn`, `optimalReturn`, `optimalActionReturn`: the trajectory of a policy,
  its return $V^\pi$, the optimal return $V^*$ and the optimal action value $Q^*$.
* `optimalReturn_sub_policyReturn_le`: the bound above.

**Reading.** An error $\varepsilon$ in every recommended action costs at most
$\varepsilon / (1 - \gamma)$ in return, from every state; the bound is attained (see the tests).

## References

* J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in
  Reinforcement Learning (EWRL 2008), Springer (2008), Proposition 1, in substance.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1) (2014), Section
  5.1.2, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.DeterministicSystem

variable {X A : Type*}

/-- **The trajectory of a policy.** For a set $X$ of states, actions $A$, a transition function
$f : X \times A \to X$, a policy $\pi : X \to A$ and a state $y$, the states $y_0 = y$ and
$y_{t+1} = f(y_t, \pi(y_t))$.

Source: J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances
in Reinforcement Learning (EWRL 2008), Springer (2008), Section 2, in substance. Introduced here,
as notation: this definition. -/
def stateSeq (f : X → A → X) (π : X → A) (y : X) : ℕ → X
  | 0 => y
  | t + 1 => f (stateSeq f π y t) (π (stateSeq f π y t))

/-- **The return of a policy.** For a set $X$ of states, actions $A$, a transition function
$f : X \times A \to X$, rewards $r : X \times A \to \mathbb{R}$, a real $\gamma$, a policy
$\pi : X \to A$ and a state $y$, the return $V^\pi(y) = \sum_{t \ge 0} \gamma^t r(y_t, \pi(y_t))$
along the trajectory $y_0 = y$, $y_{t+1} = f(y_t, \pi(y_t))$; it is $0$ when the series is not
summable.

Source: J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances
in Reinforcement Learning (EWRL 2008), Springer (2008), Section 2, in substance. Introduced here,
as notation: this definition. -/
noncomputable def policyReturn (f : X → A → X) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (y : X) :
    ℝ :=
  ∑' t, γ ^ t * r (stateSeq f π y t) (π (stateSeq f π y t))

/-- **The optimal return.** For a set $X$ of states, actions $A$, a transition function
$f : X \times A \to X$, rewards $r : X \times A \to \mathbb{R}$ and a real $\gamma$,
$V^*(y) = \sup_\pi V^\pi(y)$, the supremum over all policies $\pi : X \to A$; it is $0$ when the
returns are not bounded above or there is no policy.

Source: J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances
in Reinforcement Learning (EWRL 2008), Springer (2008), Section 2, in substance. Introduced here,
as notation: this definition. -/
noncomputable def optimalReturn (f : X → A → X) (r : X → A → ℝ) (γ : ℝ) (y : X) : ℝ :=
  ⨆ π : X → A, policyReturn f r γ π y

/-- **The optimal action value.** For a set $X$ of states, actions $A$, a transition function
$f : X \times A \to X$, rewards $r : X \times A \to \mathbb{R}$ and a real $\gamma$,
$Q^*(y, a) = r(y, a) + \gamma V^*(f(y, a))$.

Source: J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances
in Reinforcement Learning (EWRL 2008), Springer (2008), Section 2, in substance. Introduced here,
as notation: this definition. -/
noncomputable def optimalActionReturn (f : X → A → X) (r : X → A → ℝ) (γ : ℝ) (y : X) (a : A) :
    ℝ :=
  r y a + γ * optimalReturn f r γ (f y a)

variable {f : X → A → X} {r : X → A → ℝ} {γ : ℝ}

-- The states after the first step are those of the trajectory from the next state.
private theorem stateSeq_succ (π : X → A) (y : X) (t : ℕ) :
    stateSeq f π y (t + 1) = stateSeq f π (f y (π y)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stateSeq, ih]; rfl

-- The discounted rewards along a trajectory lie between `0` and `γ ^ t`.
private theorem term_mem (hr : ∀ y a, r y a ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) (π : X → A)
    (y : X) (t : ℕ) :
    0 ≤ γ ^ t * r (stateSeq f π y t) (π (stateSeq f π y t)) ∧
      γ ^ t * r (stateSeq f π y t) (π (stateSeq f π y t)) ≤ γ ^ t := by
  have h := hr (stateSeq f π y t) (π (stateSeq f π y t))
  exact ⟨mul_nonneg (pow_nonneg hγ0 t) h.1, mul_le_of_le_one_right (pow_nonneg hγ0 t) h.2⟩

-- The discounted rewards along a trajectory are summable.
private theorem summable_term (hr : ∀ y a, r y a ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : X → A) (y : X) :
    Summable fun t => γ ^ t * r (stateSeq f π y t) (π (stateSeq f π y t)) :=
  (summable_geometric_of_lt_one hγ0 hγ1).of_nonneg_of_le (fun t => (term_mem hr hγ0 π y t).1)
    fun t => (term_mem hr hγ0 π y t).2

-- The return of a policy lies between `0` and `1 / (1 - γ)`.
private theorem policyReturn_mem (hr : ∀ y a, r y a ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : X → A) (y : X) :
    0 ≤ policyReturn f r γ π y ∧ policyReturn f r γ π y ≤ 1 / (1 - γ) := by
  refine ⟨tsum_nonneg fun t => (term_mem hr hγ0 π y t).1, ?_⟩
  rw [one_div, ← tsum_geometric_of_lt_one hγ0 hγ1]
  exact (summable_term hr hγ0 hγ1 π y).tsum_le_tsum (fun t => (term_mem hr hγ0 π y t).2)
    (summable_geometric_of_lt_one hγ0 hγ1)

-- The return of a policy is its first reward plus `γ` times its return from the next state.
private theorem policyReturn_eq (hr : ∀ y a, r y a ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : X → A) (y : X) :
    policyReturn f r γ π y = r y (π y) + γ * policyReturn f r γ π (f y (π y)) := by
  rw [policyReturn, (summable_term hr hγ0 hγ1 π y).tsum_eq_zero_add, policyReturn,
    ← tsum_mul_left]
  simp only [stateSeq_succ, pow_zero, one_mul]
  congr 1
  exact tsum_congr fun t => by ring

-- The returns of the policies from a state are bounded above.
private theorem bddAbove_policyReturn (hr : ∀ y a, r y a ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (y : X) : BddAbove (Set.range fun π : X → A => policyReturn f r γ π y) :=
  ⟨1 / (1 - γ), by rintro _ ⟨π, rfl⟩; exact (policyReturn_mem hr hγ0 hγ1 π y).2⟩

/-- **For a set $X$ of states, actions $A$, a transition function $f : X \times A \to X$, rewards
$r : X \times A \to [0, 1]$ and $0 \le \gamma < 1$, a policy whose actions are within $\varepsilon$
of optimal at every state is within $\varepsilon / (1 - \gamma)$ of the optimal return at every
state.** If $Q^*(y, \pi(y)) \ge V^*(y) - \varepsilon$ for every state $y$, then
$V^*(y) - V^\pi(y) \le \varepsilon / (1 - \gamma)$ for every state $y$. The set of states may be
infinite, and $\varepsilon$ is any real number.

Source: J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances
in Reinforcement Learning (EWRL 2008), Springer (2008), Proposition 1, in substance; R. Munos,
*From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and
Planning*, Foundations and Trends in Machine Learning 7(1) (2014), Section 5.1.2, in substance. -/
theorem optimalReturn_sub_policyReturn_le (hr : ∀ y a, r y a ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : X → A} {ε : ℝ}
    (h : ∀ y, optimalReturn f r γ y - ε ≤ optimalActionReturn f r γ y (π y)) (y : X) :
    optimalReturn f r γ y - policyReturn f r γ π y ≤ ε / (1 - γ) := by
  have : Nonempty X := ⟨y⟩
  have : Nonempty (X → A) := ⟨π⟩
  set g : X → ℝ := fun z => optimalReturn f r γ z - policyReturn f r γ π z with hg
  have hbdd : BddAbove (Set.range g) := by
    refine ⟨1 / (1 - γ), ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 : optimalReturn f r γ z ≤ 1 / (1 - γ) :=
      ciSup_le fun σ => (policyReturn_mem (f := f) hr hγ0 hγ1 σ z).2
    have h2 := (policyReturn_mem (f := f) hr hγ0 hγ1 π z).1
    simp only [hg]
    linarith
  -- one step: `g z ≤ ε + γ g (f z (π z))`
  have hstep : ∀ z, g z ≤ ε + γ * ⨆ w, g w := by
    intro z
    have hz := h z
    rw [optimalActionReturn] at hz
    have heq := policyReturn_eq (f := f) hr hγ0 hγ1 π z
    have hle : g (f z (π z)) ≤ ⨆ w, g w := le_ciSup hbdd _
    have : g z ≤ ε + γ * g (f z (π z)) := by
      simp only [hg] at hle ⊢
      rw [heq]
      linarith
    nlinarith
  have hD : (⨆ w, g w) ≤ ε + γ * ⨆ w, g w := ciSup_le hstep
  have hD' : (⨆ w, g w) ≤ ε / (1 - γ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact (le_ciSup hbdd y).trans hD'

end Cslib.Algorithms.Lean.MarkovDecision.DeterministicSystem
