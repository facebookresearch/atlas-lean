/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Accidents that do not depend on what you do

At every step, with probability $\varepsilon$, something happens that the agent does not control,
and the state jumps. Should the agent plan differently?

The process $M$ has rewards $r(s, a)$, transition probabilities $P(s, a, s')$ and a discount
$0 \le \gamma < 1$. With accidents of law $Q(s, a, \cdot)$, the next state is drawn from
$(1 - \varepsilon) P(s, a, \cdot) + \varepsilon Q(s, a, \cdot)$ and the rewards are unchanged; this
is the process $M_Q$. Let $U$ be the optimal value of $M$ with the smaller discount
$d = \gamma(1 - \varepsilon)$, and $U^\pi$ the value of a policy $\pi$ in $M$ with discount $d$.

* `sameJumps`: if the accidents have the same law $\nu$ in every state and after every action, the
  values with discount $\gamma$ are $U^\pi + \gamma\varepsilon\, \nu \cdot U^\pi/(1 - \gamma)$ and
  $U + \gamma\varepsilon\, \nu \cdot U/(1 - \gamma)$, and the optimal policies of $M_\nu$ are those
  of $M$ with discount $d$.
* `anyJumps`: for every law of accidents the optimal value lies between
  $U + \gamma\varepsilon \min U/(1 - \gamma)$ and $U + \gamma\varepsilon \max U/(1 - \gamma)$; a
  policy that is optimal with discount $d$ has the largest worst-case value, and the worst case is
  reached by accidents that always lead to a state of least $U$.
* `accidents_change_plan`: in an example with two states, accidents that depend on the action
  change the best action.

**Reading.** Accidents whose law does not depend on the state or the action change the values, but
the best plans are those of the shorter horizon given by $d = \gamma(1 - \varepsilon)$: the
probability of the accidents matters, the place where one lands does not. The same plans have the
largest value at every state when the law of the accidents is the worst possible one. Accidents
that depend on what one does can change the best plan. Nothing is claimed on an unknown
$\varepsilon$, on learning, or on infinite sets of states.

## Implementation notes

The process with accidents is defined for any real $\varepsilon$ and any real kernel; the theorems
state when it is stochastic. Policies are deterministic and stationary.

## References

* G. N. Iyengar, *Robust Dynamic Programming*, Mathematics of Operations Research 30 (2005) (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.AccidentalJumps

open Finset Filter Topology Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-- **Process with accidental jumps.** Let $M$ be a Markov decision process with rewards $r(s, a)$
and transition probabilities $P(s, a, s')$, let $\varepsilon$ be a real number and $Q(s, a, s')$ a
kernel, the law of the accidents. The process with accidental jumps has the rewards $r$ and the
transitions

$$(1 - \varepsilon)\, P(s, a, s') + \varepsilon\, Q(s, a, s'),$$

so that, when $0 \le \varepsilon \le 1$ and $Q(s, a, \cdot)$ is a law, the next state is drawn from
$Q(s, a, \cdot)$ with probability $\varepsilon$ and from $P(s, a, \cdot)$ otherwise.

Source: introduced here. -/
noncomputable def withJumps (M : MDP S A ℝ) (ε : ℝ) (Q : S → A → S → ℝ) : MDP S A ℝ where
  reward := M.reward
  prob s a s' := (1 - ε) * M.prob s a s' + ε * Q s a s'

-- The discount `γ(1 - ε)` is below `1` when `0 ≤ γ < 1` and `0 ≤ ε`.
theorem jumpDiscount_lt_one {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε) :
    γ * (1 - ε) < 1 := by
  nlinarith

/-! ### Action values with jumps -/

-- The action values with jumps are those of the process with discount `γ(1 - ε)` plus the jump
-- term.
private lemma qValue_withJumps (M : MDP S A ℝ) (γ ε : ℝ) (Q : S → A → S → ℝ) (V : S → ℝ)
    (s : S) (a : A) :
    qValue (withJumps M ε Q) γ V s a =
      qValue M (γ * (1 - ε)) V s a + γ * ε * ∑ y, Q s a y * V y := by
  simp only [qValue, withJumps, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

-- Adding a constant to the value adds the discount times the constant to the action values.
private lemma qValue_add_const {M : MDP S A ℝ} (hM : M.Stochastic) (δ : ℝ) (V : S → ℝ) (c : ℝ)
    (s : S) (a : A) :
    qValue M δ (fun y => V y + c) s a = qValue M δ V s a + δ * c := by
  simp only [qValue, mul_add, sum_add_distrib, ← sum_mul, hM.2 s a, one_mul]
  ring

-- With jumps of law `ν`, stochasticity gives `ε ∑ ν = ε`.
private lemma mul_sum_eq {M : MDP S A ℝ} (hM : M.Stochastic) {ε : ℝ} {ν : S → ℝ}
    (hJ : (withJumps M ε fun _ _ => ν).Stochastic) (s : S) (a : A) : ε * ∑ y, ν y = ε := by
  have h := hJ.2 s a
  simp only [withJumps, sum_add_distrib, ← mul_sum, hM.2 s a] at h
  linarith

-- If the Bellman image of `W` is below `W`, the optimal value is below `W`.
private lemma optimalValue_le_of_bellman_le [Fintype A] [Nonempty A] {N : MDP S A ℝ}
    (hN : N.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W : S → ℝ}
    (h : bellman N γ W ≤ W) : optimalValue N γ hN hγ0 hγ1 ≤ W := by
  have hle : ∀ n, valueIteration N γ n W ≤ W := by
    intro n
    induction n with
    | zero => exact le_refl W
    | succ n ih =>
        simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
        exact (bellman_mono hN hγ0 ih).trans h
  intro s
  exact le_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp
    (tendsto_valueIteration hN hγ0 hγ1 W)) fun n => hle n s

/-! ### The same jump law everywhere -/

variable [Fintype A] [Nonempty A]

/-- **If the accidents have the same law $\nu$ everywhere and
$0 \le d = \gamma(1 - \varepsilon) < 1$, the value of every policy with discount $\gamma$ is
$U^\pi + \gamma\varepsilon\, \nu \cdot U^\pi/(1 - \gamma)$, the optimal value is
$U + \gamma\varepsilon\, \nu \cdot U/(1 - \gamma)$, and the optimal policies are those of the
process without accidents with discount $d$.** Let $M$ be a Markov decision process with a finite
set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s') \ge 0$ with $\sum_{s'} P(s, a, s') = 1$, and let $0 \le \gamma < 1$. For
a real number $\varepsilon$ and a kernel $Q$, let $M_Q$ be the process with the rewards $r$ and the
transitions $(1 - \varepsilon) P(s, a, s') + \varepsilon Q(s, a, s')$. Let $\nu : S \to \mathbb{R}$,
let $M_\nu$ be the process for $Q(s, a, \cdot) = \nu$, and assume that its transitions are
nonnegative with rows summing to $1$ and that $0 \le d < 1$, where $d = \gamma(1 - \varepsilon)$.
Let $U^\pi$ and $U$ be the value of a deterministic stationary policy $\pi$ and the optimal value of
$M$ with discount $d$, and write $\nu \cdot V = \sum_y \nu(y) V(y)$. Then, with discount $\gamma$ in
$M_\nu$:

1. every policy $\pi$ has the value $U^\pi(s) + \gamma\varepsilon\, \nu \cdot U^\pi/(1 - \gamma)$ at
   every state $s$;
2. the optimal value is $U(s) + \gamma\varepsilon\, \nu \cdot U/(1 - \gamma)$ at every state $s$;
3. a policy is optimal in $M_\nu$ exactly when it is optimal in $M$ with discount $d$, where optimal
   means that its value equals the optimal value at every state.

Source: derived here. Background: G. N. Iyengar, *Robust Dynamic Programming*, Mathematics of
Operations Research 30 (2005) (not read; unverified). -/
theorem sameJumps (M : MDP S A ℝ) (hM : M.Stochastic) {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd0 : 0 ≤ γ * (1 - ε)) (hd1 : γ * (1 - ε) < 1) {ν : S → ℝ}
    (hJ : (withJumps M ε fun _ _ => ν).Stochastic) :
    (∀ π : S → A, policyValue (withJumps M ε fun _ _ => ν) γ hJ hγ0 hγ1 π = fun s =>
      policyValue M (γ * (1 - ε)) hM hd0 hd1 π s +
        γ * ε * (∑ y, ν y * policyValue M (γ * (1 - ε)) hM hd0 hd1 π y) / (1 - γ)) ∧
    optimalValue (withJumps M ε fun _ _ => ν) γ hJ hγ0 hγ1 = (fun s =>
      optimalValue M (γ * (1 - ε)) hM hd0 hd1 s +
        γ * ε * (∑ y, ν y * optimalValue M (γ * (1 - ε)) hM hd0 hd1 y) / (1 - γ)) ∧
    ∀ π : S → A, (policyValue (withJumps M ε fun _ _ => ν) γ hJ hγ0 hγ1 π =
        optimalValue (withJumps M ε fun _ _ => ν) γ hJ hγ0 hγ1 ↔
      policyValue M (γ * (1 - ε)) hM hd0 hd1 π = optimalValue M (γ * (1 - ε)) hM hd0 hd1) := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  -- the shifted value solves the equation with jumps, for every action
  have hshift : ∀ (V : S → ℝ) (s : S) (a : A),
      qValue (withJumps M ε fun _ _ => ν) γ
          (fun y => V y + γ * ε * (∑ y, ν y * V y) / (1 - γ)) s a =
        qValue M (γ * (1 - ε)) V s a + γ * ε * (∑ y, ν y * V y) / (1 - γ) := by
    intro V s a
    have hk := mul_sum_eq hM hJ s a
    set c := γ * ε * (∑ y, ν y * V y) / (1 - γ) with hc
    have hc' : c * (1 - γ) = γ * ε * ∑ y, ν y * V y := by
      rw [hc]
      field_simp
    have h2 : γ * ε * (c * ∑ y, ν y) = γ * c * (ε * ∑ y, ν y) := by ring
    rw [hk] at h2
    rw [qValue_withJumps, qValue_add_const hM]
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    linear_combination h2 - hc'
  -- the policy values
  have hpol : ∀ π : S → A, policyValue (withJumps M ε fun _ _ => ν) γ hJ hγ0 hγ1 π = fun s =>
      policyValue M (γ * (1 - ε)) hM hd0 hd1 π s +
        γ * ε * (∑ y, ν y * policyValue M (γ * (1 - ε)) hM hd0 hd1 π y) / (1 - γ) := by
    intro π
    refine (eq_policyValue_of_policyBellman_eq hJ hγ0 hγ1 π ?_).symm
    funext s
    simp only [policyBellman]
    rw [hshift]
    congr 1
    exact congrFun (policyBellman_policyValue hM hd0 hd1 π) s
  -- the optimal value
  have hopt : optimalValue (withJumps M ε fun _ _ => ν) γ hJ hγ0 hγ1 = (fun s =>
      optimalValue M (γ * (1 - ε)) hM hd0 hd1 s +
        γ * ε * (∑ y, ν y * optimalValue M (γ * (1 - ε)) hM hd0 hd1 y) / (1 - γ)) := by
    refine (eq_optimalValue_of_bellman_eq hJ hγ0 hγ1 ?_).symm
    funext s
    simp only [bellman, hshift]
    rw [← sup'_add]
    congr 1
    exact congrFun (bellman_optimalValue hM hd0 hd1) s
  refine ⟨hpol, hopt, fun π => ?_⟩
  rw [hpol, hopt]
  constructor
  · intro h
    rcases isEmpty_or_nonempty S with hS | hS
    · exact funext fun s => (IsEmpty.false s).elim
    obtain ⟨s₀⟩ := hS
    have hk := mul_sum_eq hM hJ s₀ (π s₀)
    set U := optimalValue M (γ * (1 - ε)) hM hd0 hd1
    set W := policyValue M (γ * (1 - ε)) hM hd0 hd1 π
    -- the difference `W - U` is a constant `D`
    set D := γ * ε * (∑ y, ν y * U y) / (1 - γ) - γ * ε * (∑ y, ν y * W y) / (1 - γ) with hD
    have hdiff : ∀ s, W s - U s = D := fun s => by
      have := congrFun h s
      rw [hD]
      linarith
    have hsum : ∑ y, ν y * W y = ∑ y, ν y * U y + D * ∑ y, ν y := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by rw [← hdiff y]; ring
    have hD0 : D = 0 := by
      have e1 : D * (1 - γ) = γ * ε * (∑ y, ν y * U y - ∑ y, ν y * W y) := by
        rw [hD]
        field_simp
      rw [hsum] at e1
      have e3 : γ * ε * (∑ y, ν y * U y - (∑ y, ν y * U y + D * ∑ y, ν y)) =
          -(γ * D * (ε * ∑ y, ν y)) := by ring
      rw [e3, hk] at e1
      have e2 : D * (1 - γ * (1 - ε)) = 0 := by linarith
      have hpos : 1 - γ * (1 - ε) ≠ 0 := by linarith
      exact (mul_eq_zero.1 e2).resolve_right hpos
    exact funext fun s => by linarith [hdiff s]
  · intro h
    rw [h]

/-! ### Any jumps -/

-- The mean of `V` under a law is at least its least value.
private lemma le_mean {q : S → ℝ} (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (V : S → ℝ)
    {m : S} (hm : ∀ y, V m ≤ V y) : V m ≤ ∑ y, q y * V y :=
  calc V m = ∑ y, q y * V m := by rw [← sum_mul, hq1, one_mul]
    _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hm y) (hq0 y)

-- The mean of `V` under a law is at most its greatest value.
private lemma mean_le {q : S → ℝ} (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (V : S → ℝ)
    {h : S} (hh : ∀ y, V y ≤ V h) : ∑ y, q y * V y ≤ V h :=
  calc ∑ y, q y * V y ≤ ∑ y, q y * V h :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hh y) (hq0 y)
    _ = V h := by rw [← sum_mul, hq1, one_mul]

/-- **For accidents of probability $0 \le \varepsilon$ with any laws, if
$0 \le d = \gamma(1 - \varepsilon)$, the value of a policy with discount $\gamma$ is at least
$U^\pi + \gamma\varepsilon \min U^\pi/(1 - \gamma)$, the optimal value lies between
$U + \gamma\varepsilon \min U/(1 - \gamma)$ and $U + \gamma\varepsilon \max U/(1 - \gamma)$, a
policy optimal with discount $d$ is guaranteed $U + \gamma\varepsilon \min U/(1 - \gamma)$, and
accidents that always lead to a state $m$ leave no policy more than
$U + \gamma\varepsilon U(m)/(1 - \gamma)$.** Let $M$ be a Markov decision process with a finite set
of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s') \ge 0$ with $\sum_{s'} P(s, a, s') = 1$, and let $0 \le \gamma < 1$. For
a real number $\varepsilon$ and a kernel $Q$, let $M_Q$ be the process with the rewards $r$ and the
transitions $(1 - \varepsilon) P(s, a, s') + \varepsilon Q(s, a, s')$. Assume $0 \le \varepsilon$
and $0 \le d$, where $d = \gamma(1 - \varepsilon)$, so that $d < 1$. Let $U^\pi$ and $U$ be the
value of a deterministic stationary policy $\pi$ and the optimal value of $M$ with discount $d$. In
the items 2 to 4, $Q$ is a kernel with $Q(s, a, s') \ge 0$ and $\sum_{s'} Q(s, a, s') = 1$ such that
the transitions of $M_Q$ are nonnegative with rows summing to $1$, and values in $M_Q$ are taken
with discount $\gamma$. Then:

1. if $\varepsilon \le 1$ and $Q$ is a kernel with $Q(s, a, s') \ge 0$ and
   $\sum_{s'} Q(s, a, s') = 1$, the transitions of $M_Q$ are nonnegative with rows summing to $1$;
2. for every policy $\pi$ and every state $m$ with $U^\pi(m) \le U^\pi(s)$ for all $s$, the value of
   $\pi$ in $M_Q$ is at least $U^\pi(s) + \gamma\varepsilon U^\pi(m)/(1 - \gamma)$ at every state
   $s$;
3. for states $m$ and $h$ with $U(m) \le U(s) \le U(h)$ for all $s$, the optimal value of $M_Q$ lies
   between $U(s) + \gamma\varepsilon U(m)/(1 - \gamma)$ and
   $U(s) + \gamma\varepsilon U(h)/(1 - \gamma)$ at every state $s$;
4. if the value of $\pi$ in $M$ with discount $d$ is $U$, then for every state $m$ with
   $U(m) \le U(s)$ for all $s$, the value of $\pi$ in $M_Q$ is at least
   $U(s) + \gamma\varepsilon U(m)/(1 - \gamma)$ at every state $s$;
5. for every state $m$, if the accidents always lead to $m$, that is $Q(s, a, s') = 1$ for $s' = m$
   and $0$ otherwise, and the transitions of $M_Q$ are nonnegative with rows summing to $1$, then
   every policy has a value at most $U(s) + \gamma\varepsilon U(m)/(1 - \gamma)$ at every state $s$.

Source: derived here. Background: G. N. Iyengar, *Robust Dynamic Programming*, Mathematics of
Operations Research 30 (2005) (not read; unverified). -/
theorem anyJumps [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic) {γ ε : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hε0 : 0 ≤ ε) (hd0 : 0 ≤ γ * (1 - ε)) :
    (∀ Q : S → A → S → ℝ, ε ≤ 1 → (∀ s a s', 0 ≤ Q s a s') → (∀ s a, ∑ s', Q s a s' = 1) →
      (withJumps M ε Q).Stochastic) ∧
    (∀ (Q : S → A → S → ℝ) (hJ : (withJumps M ε Q).Stochastic), (∀ s a s', 0 ≤ Q s a s') →
      (∀ s a, ∑ s', Q s a s' = 1) → ∀ (π : S → A) (m : S),
      (∀ s, policyValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) π m ≤
        policyValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) π s) → ∀ s,
      policyValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) π s +
          γ * ε * policyValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) π m /
            (1 - γ) ≤
        policyValue (withJumps M ε Q) γ hJ hγ0 hγ1 π s) ∧
    (∀ (Q : S → A → S → ℝ) (hJ : (withJumps M ε Q).Stochastic), (∀ s a s', 0 ≤ Q s a s') →
      (∀ s a, ∑ s', Q s a s' = 1) → ∀ m h : S,
      (∀ s, optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) m ≤
        optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) s) →
      (∀ s, optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) s ≤
        optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) h) → ∀ s,
      optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) s +
          γ * ε * optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) m /
            (1 - γ) ≤
        optimalValue (withJumps M ε Q) γ hJ hγ0 hγ1 s ∧
      optimalValue (withJumps M ε Q) γ hJ hγ0 hγ1 s ≤
        optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) s +
          γ * ε * optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) h /
            (1 - γ)) ∧
    (∀ (Q : S → A → S → ℝ) (hJ : (withJumps M ε Q).Stochastic), (∀ s a s', 0 ≤ Q s a s') →
      (∀ s a, ∑ s', Q s a s' = 1) → ∀ π : S → A,
      policyValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) π =
        optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) → ∀ m : S,
      (∀ s, optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) m ≤
        optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) s) → ∀ s,
      optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) s +
          γ * ε * optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) m /
            (1 - γ) ≤
        policyValue (withJumps M ε Q) γ hJ hγ0 hγ1 π s) ∧
    ∀ (m : S) (hJ : (withJumps M ε fun _ _ s' => if s' = m then 1 else 0).Stochastic)
      (π : S → A) (s : S),
      policyValue (withJumps M ε fun _ _ s' => if s' = m then 1 else 0) γ hJ hγ0 hγ1 π s ≤
        optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) s +
          γ * ε * optimalValue M (γ * (1 - ε)) hM hd0 (jumpDiscount_lt_one hγ0 hγ1 hε0) m /
            (1 - γ) := by
  have hd1 := jumpDiscount_lt_one hγ0 hγ1 hε0
  have h1γ : 0 < 1 - γ := by linarith
  have hγε : 0 ≤ γ * ε := mul_nonneg hγ0 hε0
  set U := optimalValue M (γ * (1 - ε)) hM hd0 hd1 with hU
  -- the lower bound for a policy
  have hpol : ∀ (Q : S → A → S → ℝ) (hJ : (withJumps M ε Q).Stochastic),
      (∀ s a s', 0 ≤ Q s a s') → (∀ s a, ∑ s', Q s a s' = 1) → ∀ (π : S → A) (m : S),
      (∀ s, policyValue M (γ * (1 - ε)) hM hd0 hd1 π m ≤
        policyValue M (γ * (1 - ε)) hM hd0 hd1 π s) → ∀ s,
      policyValue M (γ * (1 - ε)) hM hd0 hd1 π s +
          γ * ε * policyValue M (γ * (1 - ε)) hM hd0 hd1 π m / (1 - γ) ≤
        policyValue (withJumps M ε Q) γ hJ hγ0 hγ1 π s := by
    intro Q hJ hQ0 hQ1 π m hm
    set W := policyValue M (γ * (1 - ε)) hM hd0 hd1 π
    set c := γ * ε * W m / (1 - γ) with hc
    have hc' : c * (1 - γ) = γ * ε * W m := by rw [hc]; field_simp
    refine le_policyValue_of_le_policyBellman hJ hγ0 hγ1 π fun s => ?_
    simp only [policyBellman]
    rw [qValue_withJumps, qValue_add_const hM]
    have hW := congrFun (policyBellman_policyValue hM hd0 hd1 π) s
    simp only [policyBellman] at hW
    rw [hW]
    have hQW := le_mean (hQ0 s (π s)) (hQ1 s (π s)) W hm
    have hsum : ∑ y, Q s (π s) y * (W y + c) = ∑ y, Q s (π s) y * W y + c := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hQ1 s (π s), one_mul]
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left hQW hγε]
  refine ⟨fun Q hε1 hQ0 hQ1 => ⟨fun s a s' => ?_, fun s a => ?_⟩, hpol, ?_, ?_, ?_⟩
  · simp only [withJumps]
    have := hM.1 s a s'
    have := hQ0 s a s'
    nlinarith
  · simp only [withJumps, sum_add_distrib, ← mul_sum, hM.2 s a, hQ1 s a]
    ring
  · intro Q hJ hQ0 hQ1 m h hm hh s
    constructor
    · -- a greedy policy for `U` does at least as well
      have hg := policyValue_greedy hM hd0 hd1
      have hlow := hpol Q hJ hQ0 hQ1 (greedy M (γ * (1 - ε)) U) m (by rw [hg]; exact hm) s
      rw [hg] at hlow
      exact hlow.trans (policyValue_le_optimalValue hJ hγ0 hγ1 _ s)
    · -- the Bellman image of the shifted value is below it
      set c := γ * ε * U h / (1 - γ) with hc
      have hc' : c * (1 - γ) = γ * ε * U h := by rw [hc]; field_simp
      refine optimalValue_le_of_bellman_le hJ hγ0 hγ1 (W := fun s => U s + c) (fun x => ?_) s
      refine sup'_le _ _ fun a _ => ?_
      rw [qValue_withJumps, qValue_add_const hM]
      have hb : bellman M (γ * (1 - ε)) U = U := by
        rw [hU]
        exact bellman_optimalValue hM hd0 hd1
      have hqa : qValue M (γ * (1 - ε)) U x a ≤ U x :=
        calc qValue M (γ * (1 - ε)) U x a ≤ bellman M (γ * (1 - ε)) U x := le_sup' _ (mem_univ a)
          _ = U x := congrFun hb x
      have hQU := mean_le (hQ0 x a) (hQ1 x a) U hh
      have hsum : ∑ y, Q x a y * (U y + c) = ∑ y, Q x a y * U y + c := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hQ1 x a, one_mul]
      rw [hsum]
      nlinarith [mul_le_mul_of_nonneg_left hQU hγε]
  · intro Q hJ hQ0 hQ1 π hπ m hm s
    have h := hpol Q hJ hQ0 hQ1 π m (by rw [hπ]; exact hm) s
    rwa [hπ] at h
  · intro m hJ π s
    have hopt := (sameJumps M hM hγ0 hγ1 hd0 hd1 hJ).2.1
    have h := policyValue_le_optimalValue hJ hγ0 hγ1 π s
    rw [hopt] at h
    simpa [ite_mul, sum_ite_eq'] using h

/-! ### Jumps that depend on the action -/

-- The world of the example: states `0` and `1`, where `1` is a trap; every action keeps the
-- state; at `0` the action `0` (risky) pays `4` and the action `1` (safe) pays `3`; the trap pays
-- `0`.
@[nolint docBlame]
noncomputable def exampleWorld : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 then (if a = 0 then 4 else 3) else 0
  prob s _ s' := if s' = s then 1 else 0

-- The jumps of the example: after the risky action to the trap, after the safe action nowhere.
@[nolint docBlame]
noncomputable def exampleJumps (s a s' : Fin 2) : ℝ :=
  if a = 0 then (if s' = 1 then 1 else 0) else (if s' = s then 1 else 0)

-- The world of the example is stochastic.
theorem exampleWorld_stochastic : exampleWorld.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [exampleWorld]
    split_ifs <;> norm_num
  · fin_cases s <;> simp [exampleWorld]

-- Every element of `Fin 2` is `0` or `1`.
private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

-- The largest of two values on `Fin 2`.
private lemma sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun a _ => by fin_cases a <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

/-- **With two states, a trap and a choice between a risky action that pays $4$ and a safe one that
pays $3$, accidents of probability $1/2$ that follow the risky action into the trap make the safe
action the only optimal one with discount $1/2$, while without accidents and with discount $1/4$ the
risky action is the only optimal one.** Take two states, $0$ and the trap $1$, and two actions, the
risky action $0$ and the safe action $1$. Every action keeps the state. At the state $0$ the risky
action pays $4$ and the safe action pays $3$; the trap pays $0$. Let $M$ be this process. The
accidents lead to the trap after the risky action and keep the state after the safe action:
$Q(s, 0, \cdot)$ is the point mass at $1$ and $Q(s, 1, \cdot)$ the point mass at $s$. Let $M_Q$ be
the process with the transitions $\tfrac12 P + \tfrac12 Q$, that is $\varepsilon = 1/2$, so that
$\gamma = 1/2$ gives $d = \gamma(1 - \varepsilon) = 1/4$. Then:

1. $Q(s, a, s') \ge 0$ and $\sum_{s'} Q(s, a, s') = 1$ for all $s, a$;
2. the optimal value of $M$ with discount $1/4$ is $(16/3, 0)$;
3. with discount $1/4$, the value at $0$ of a policy $\pi$ in $M$ is $16/3$ if $\pi(0)$ is the risky
   action and $4$ otherwise;
4. a policy is optimal in $M$ with discount $1/4$ exactly when it takes the risky action at $0$;
5. if the transitions of $M_Q$ are nonnegative with rows summing to $1$, the optimal value of $M_Q$
   with discount $1/2$ is $(6, 0)$, the value at $0$ of a policy $\pi$ is $16/3$ if $\pi(0)$ is the
   risky action and $6$ otherwise, and a policy is optimal exactly when it takes the safe action at
   $0$.

Source: derived here. Background: G. N. Iyengar, *Robust Dynamic Programming*, Mathematics of
Operations Research 30 (2005) (not read; unverified). -/
theorem accidents_change_plan :
    (∀ s a s', 0 ≤ exampleJumps s a s') ∧ (∀ s a, ∑ s', exampleJumps s a s' = 1) ∧
    optimalValue exampleWorld (1 / 4) exampleWorld_stochastic (by norm_num) (by norm_num) =
      ![16 / 3, 0] ∧
    (∀ π : Fin 2 → Fin 2,
      policyValue exampleWorld (1 / 4) exampleWorld_stochastic (by norm_num) (by norm_num) π 0 =
        if π 0 = 0 then 16 / 3 else 4) ∧
    (∀ π : Fin 2 → Fin 2,
      policyValue exampleWorld (1 / 4) exampleWorld_stochastic (by norm_num) (by norm_num) π =
        optimalValue exampleWorld (1 / 4) exampleWorld_stochastic (by norm_num) (by norm_num) ↔
      π 0 = 0) ∧
    ∀ hJ : (withJumps exampleWorld (1 / 2) exampleJumps).Stochastic,
      optimalValue (withJumps exampleWorld (1 / 2) exampleJumps) (1 / 2) hJ (by norm_num)
          (by norm_num) = ![6, 0] ∧
      (∀ π : Fin 2 → Fin 2,
        policyValue (withJumps exampleWorld (1 / 2) exampleJumps) (1 / 2) hJ (by norm_num)
          (by norm_num) π 0 = if π 0 = 0 then 16 / 3 else 6) ∧
      ∀ π : Fin 2 → Fin 2,
        policyValue (withJumps exampleWorld (1 / 2) exampleJumps) (1 / 2) hJ (by norm_num)
            (by norm_num) π =
          optimalValue (withJumps exampleWorld (1 / 2) exampleJumps) (1 / 2) hJ (by norm_num)
            (by norm_num) ↔
        π 0 = 1 := by
  -- the values in the world with discount `1/4`
  have hw : ∀ π : Fin 2 → Fin 2,
      policyValue exampleWorld (1 / 4) exampleWorld_stochastic (by norm_num) (by norm_num) π =
        ![if π 0 = 0 then 16 / 3 else 4, 0] := by
    intro π
    refine (eq_policyValue_of_policyBellman_eq exampleWorld_stochastic (by norm_num)
      (by norm_num) π ?_).symm
    funext s
    rcases fin_two_cases (π 0) with h0 | h0 <;> rcases fin_two_cases (π 1) with h1 | h1 <;>
      fin_cases s <;> simp [policyBellman, qValue, exampleWorld, h0, h1] <;>
      norm_num
  have hwopt : optimalValue exampleWorld (1 / 4) exampleWorld_stochastic (by norm_num)
      (by norm_num) = ![16 / 3, 0] := by
    refine (eq_optimalValue_of_bellman_eq exampleWorld_stochastic (by norm_num)
      (by norm_num) ?_).symm
    funext s
    simp only [bellman, sup'_fin_two]
    fin_cases s
    · simp [qValue, exampleWorld]
      norm_num
    · simp [qValue, exampleWorld]
  -- the values with the jumps and discount `1/2`
  have hj : ∀ (hJ : (withJumps exampleWorld (1 / 2) exampleJumps).Stochastic)
      (π : Fin 2 → Fin 2),
      policyValue (withJumps exampleWorld (1 / 2) exampleJumps) (1 / 2) hJ (by norm_num)
          (by norm_num) π = ![if π 0 = 0 then 16 / 3 else 6, 0] := by
    intro hJ π
    refine (eq_policyValue_of_policyBellman_eq hJ (by norm_num) (by norm_num) π ?_).symm
    funext s
    rcases fin_two_cases (π 0) with h0 | h0 <;> rcases fin_two_cases (π 1) with h1 | h1 <;>
      fin_cases s <;>
      simp [policyBellman, qValue, withJumps, exampleWorld, exampleJumps, Fin.sum_univ_two, h0,
        h1] <;> norm_num
  have hjopt : ∀ hJ : (withJumps exampleWorld (1 / 2) exampleJumps).Stochastic,
      optimalValue (withJumps exampleWorld (1 / 2) exampleJumps) (1 / 2) hJ (by norm_num)
          (by norm_num) = ![6, 0] := by
    intro hJ
    refine (eq_optimalValue_of_bellman_eq hJ (by norm_num) (by norm_num) ?_).symm
    funext s
    simp only [bellman, sup'_fin_two]
    fin_cases s
    · simp [qValue, withJumps, exampleWorld, exampleJumps, Fin.sum_univ_two]
      norm_num
    · simp [qValue, withJumps, exampleWorld, exampleJumps, Fin.sum_univ_two]
  refine ⟨fun s a s' => ?_, fun s a => ?_, hwopt, fun π => by rw [hw]; simp, fun π => ?_,
    fun hJ => ⟨hjopt hJ, fun π => by rw [hj]; simp, fun π => ?_⟩⟩
  · simp only [exampleJumps]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [exampleJumps]
  · rw [hw, hwopt]
    rcases fin_two_cases (π 0) with h0 | h0
    · simp [h0]
    · simp only [h0]
      constructor
      · intro h
        have := congrFun h 0
        norm_num at this
      · intro h
        exact absurd h (by decide)
  · rw [hj, hjopt]
    rcases fin_two_cases (π 0) with h0 | h0
    · simp only [h0]
      constructor
      · intro h
        have := congrFun h 0
        norm_num at this
      · intro h
        exact absurd h (by decide)
    · simp [h0]

end Cslib.Algorithms.Lean.MarkovDecision.AccidentalJumps
