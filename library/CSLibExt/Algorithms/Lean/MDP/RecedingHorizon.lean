/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replanning with a receding horizon

A receding-horizon rule solves, in the current state, the problem of the next $h$ steps with no
terminal value and plays the first action of an optimal policy for these steps; then it replans from
the next state. How much can it lose, and does a longer horizon help in every process? With rewards
in $[a, b]$ and a discount $0 \le \gamma < 1$ it loses at most $\gamma^h (b - a) / (1 - \gamma)$,
and this bound is attained; but in a process with a delayed bonus and $\gamma = 1/2$, at the start
the horizon $1$ is optimal, the horizon $2$ loses $3/8$, and every horizon $h \ge 3$ is optimal
again.

**Setting.** $M$ is a Markov decision process with finitely many states, a nonempty finite set of
actions, real rewards $r(s, x)$ and transition probabilities. $T$ is its Bellman optimality
operator for a discount $0 \le \gamma < 1$, $V^*$ its optimal value, $V^\pi$ the value of a
deterministic stationary policy $\pi$, and $V_H = T^H 0$ the optimal value over $H$ steps with
no terminal value. A policy plays the rule with the horizon $h = H + 1$ when it is greedy for
$V_H$: in every state $s$ its action maximizes $r(s, x) + \gamma \sum_{s'} P(s, x, s') V_H(s')$.

* `optimalValue_le_policyValue_add`: for $0 \le \gamma < 1$, if every reward lies in $[a, b]$ and
  $\pi$ is greedy for $V_H$, then $V^*(s) \le V^\pi(s) + \gamma^{H+1} (b - a) / (1 - \gamma)$ in
  every state $s$.
* `chainMDP`, `chainMDP_stochastic`: from the start, one action pays $1$ and stays, the other pays
  $1$ and enters a chain of $H$ states that pay $1$ each and lead to a state that pays $0$ forever.
* `chainMDP_loss`: for $0 \le \gamma < 1$, the policy that enters the chain is greedy for $V_H$,
  and it loses exactly $\gamma^{H+1} / (1 - \gamma)$ at the start.
* `delayedBonusMDP`, `delayedBonusMDP_stochastic`: from the start, one action pays $1$ and stays,
  the other pays $0$ and leads to a state that pays $13/4$ once and leads to a state that pays $0$
  forever.
* `delayedBonusMDP_horizons`: for $\gamma = 1/2$ the optimal value at the start is $2$; every
  policy greedy for $V_0$ or for $V_H$ with $H \ge 2$ is optimal at the start, and every policy
  greedy for $V_1$ loses $3/8$ there.

**Reading.** The bound falls by a factor $\gamma$ for each step added to the horizon; with the
rewards in $[0, 1]$ and the horizon $1$ it is $\gamma / (1 - \gamma)$. The bound is a guarantee for
every horizon, not a loss that decreases with the horizon: in the process with a delayed bonus the
rule loses $3/8$ at the start with the horizon $2$, and nothing there with the horizon $1$ or with
any horizon $h \ge 3$.

## References

* O. Hernández-Lerma and J. B. Lasserre, *Error bounds for rolling horizon policies in
  discrete-time Markov control processes*, IEEE Transactions on Automatic Control 35 (1990).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RecedingHorizon

open Finset Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

/-! ### Bellman operators and constants -/

-- Adding a constant to a function adds `γ` times the constant to every one-step value.
private theorem qValue_add_const {S A : Type*} [Fintype S] {M : MDP S A ℝ} (hM : M.Stochastic)
    (γ : ℝ) (V : S → ℝ) (κ : ℝ) (s : S) (x : A) :
    qValue M γ (fun s' => V s' + κ) s x = qValue M γ V s x + γ * κ := by
  simp only [qValue, mul_add, sum_add_distrib, ← sum_mul, hM.2 s x, one_mul]
  ring

private theorem sup'_add_const {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (κ : ℝ) :
    univ.sup' univ_nonempty (fun x => f x + κ) = univ.sup' univ_nonempty f + κ := by
  apply le_antisymm
  · exact sup'_le _ _ fun x _ => by linarith [le_sup' f (mem_univ x)]
  · obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' univ_nonempty f
    rw [hx]
    exact le_sup' (fun x => f x + κ) (mem_univ x)

private theorem bellman_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ) (V : S → ℝ) (κ : ℝ) :
    bellman M γ (fun s' => V s' + κ) = fun s => bellman M γ V s + γ * κ := by
  funext s
  have e : qValue M γ (fun s' => V s' + κ) s = fun x => qValue M γ V s x + γ * κ :=
    funext (qValue_add_const hM γ V κ s)
  simp only [bellman, e]
  exact sup'_add_const _ _

private theorem iterate_bellman_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ) :
    ∀ (n : ℕ) (V : S → ℝ) (κ : ℝ),
      (bellman M γ)^[n] (fun s => V s + κ) = fun s => (bellman M γ)^[n] V s + γ ^ n * κ
  | 0, V, κ => by simp
  | n + 1, V, κ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_bellman_add_const hM γ n, bellman_add_const hM]
    funext s
    ring

private theorem iterate_bellman_mono {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) {V W : S → ℝ} (h : V ≤ W) :
    ∀ n, (bellman M γ)^[n] V ≤ (bellman M γ)^[n] W
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bellman_mono hM hγ0 (iterate_bellman_mono hM hγ0 h n)

-- With rewards at most `r₁`, the optimal value is at most `r₁ / (1 - γ)`.
private theorem optimalValue_le_div {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r₁ : ℝ}
    (hr₁ : ∀ s x, M.reward s x ≤ r₁) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s ≤ r₁ / (1 - γ) := by
  have : Nonempty S := ⟨s⟩
  obtain ⟨s₁, -, hs₁⟩ := exists_mem_eq_sup' univ_nonempty (optimalValue M γ hM hγ0 hγ1)
  have hmax : ∀ s', optimalValue M γ hM hγ0 hγ1 s' ≤ optimalValue M γ hM hγ0 hγ1 s₁ :=
    fun s' => hs₁ ▸ le_sup' _ (mem_univ s')
  have h1 : optimalValue M γ hM hγ0 hγ1 s₁ ≤ r₁ + γ * optimalValue M γ hM hγ0 hγ1 s₁ := by
    conv_lhs => rw [← bellman_optimalValue hM hγ0 hγ1]
    refine sup'_le _ _ fun x _ => ?_
    have hsum : ∑ s', M.prob s₁ x s' * optimalValue M γ hM hγ0 hγ1 s' ≤
        optimalValue M γ hM hγ0 hγ1 s₁ := by
      calc ∑ s', M.prob s₁ x s' * optimalValue M γ hM hγ0 hγ1 s'
          ≤ ∑ s', M.prob s₁ x s' * optimalValue M γ hM hγ0 hγ1 s₁ :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hmax s') (hM.1 _ _ _)
        _ = _ := by rw [← sum_mul, hM.2, one_mul]
    simp only [qValue]
    nlinarith [hr₁ s₁ x, mul_le_mul_of_nonneg_left hsum hγ0]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [hmax s]

/-! ### The loss of the receding-horizon rule -/

/-- **With rewards in $[a, b]$ and a discount $0 \le \gamma < 1$, the receding-horizon rule with the
horizon $H + 1$ loses at most $\gamma^{H+1} (b - a) / (1 - \gamma)$.** Let $M$ be a Markov decision
process with a finite set of states, a finite nonempty set of actions, rewards $a \le r(s, x) \le b$
and transition probabilities $P(s, x, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $T$ be the Bellman optimality operator,
$(TV)(s) = \max_x \bigl(r(s, x) + \gamma \sum_{s'} P(s, x, s') V(s')\bigr)$, let $V^*$ be the
optimal value and $V_H = T^H 0$ the optimal value over $H$ steps with no terminal value. Let $\pi$
be a deterministic stationary policy greedy for $V_H$: in every state $s$ its action $\pi(s)$
maximizes $r(s, x) + \gamma \sum_{s'} P(s, x, s') V_H(s')$; this is the receding-horizon rule with
the horizon $H + 1$. Let $V^\pi$ be its value. Then for every state $s$,
$$V^*(s) \le V^\pi(s) + \frac{\gamma^{H+1} (b - a)}{1 - \gamma}.$$

Source: in substance, bounds of this order for rolling horizon policies are in O. Hernández-Lerma
and J. B. Lasserre, *Error bounds for rolling horizon policies in discrete-time Markov control
processes*, IEEE Transactions on Automatic Control 35 (1990). Derived here: this form, with the
constant $\gamma^{H+1} (b - a) / (1 - \gamma)$. -/
theorem optimalValue_le_policyValue_add {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {a b : ℝ}
    (ha : ∀ s x, a ≤ M.reward s x) (hb : ∀ s x, M.reward s x ≤ b) (H : ℕ) (π : S → A)
    (hπ : policyBellman M γ π (finiteHorizonValue M γ H) =
      bellman M γ (finiteHorizonValue M γ H)) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s ≤
      policyValue M γ hM hγ0 hγ1 π s + γ ^ (H + 1) * (b - a) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  set c := a / (1 - γ) with hc
  set Z : S → ℝ := fun _ => 0
  have hVH : finiteHorizonValue M γ H = (bellman M γ)^[H] Z := rfl
  -- the constant `c` is below its Bellman update
  have hW0 : (fun s => Z s + c) ≤ bellman M γ (fun s => Z s + c) := by
    intro s'
    obtain ⟨x⟩ := (inferInstance : Nonempty A)
    refine le_trans ?_ (le_sup' _ (mem_univ x))
    rw [qValue_add_const hM]
    have hq : qValue M γ Z s' x = M.reward s' x := by simp [qValue, Z]
    rw [hq]
    have : c = a + γ * c := by rw [hc]; field_simp; ring
    simp only [Z, zero_add]
    linarith [ha s' x]
  set W' := (bellman M γ)^[H] (fun s => Z s + c) with hW'
  have hW'eq : W' = fun s => finiteHorizonValue M γ H s + γ ^ H * c := by
    rw [hW', iterate_bellman_add_const hM, hVH]
  have hle : W' ≤ (bellman M γ)^[H + 1] (fun s => Z s + c) := by
    rw [Function.iterate_succ_apply]
    exact iterate_bellman_mono hM hγ0 hW0 H
  have hpol : policyBellman M γ π W' = (bellman M γ)^[H + 1] (fun s => Z s + c) := by
    rw [Function.iterate_succ_apply', ← hW', hW'eq, bellman_add_const hM]
    funext s'
    have e := qValue_add_const hM γ (finiteHorizonValue M γ H) (γ ^ H * c) s' (π s')
    change qValue M γ (fun s'' => finiteHorizonValue M γ H s'' + γ ^ H * c) s' (π s') = _
    rw [e]
    have := congrFun hπ s'
    simp only [policyBellman] at this
    rw [this]
  have hWπ : W' ≤ policyValue M γ hM hγ0 hγ1 π :=
    le_policyValue_of_le_policyBellman hM hγ0 hγ1 π (hpol ▸ hle)
  have hlow : (bellman M γ)^[H + 1] (fun s => Z s + c) ≤ policyValue M γ hM hγ0 hγ1 π := by
    rw [← hpol]
    calc policyBellman M γ π W' ≤ policyBellman M γ π (policyValue M γ hM hγ0 hγ1 π) :=
          policyBellman_mono hM hγ0 π hWπ
      _ = policyValue M γ hM hγ0 hγ1 π := policyBellman_policyValue hM hγ0 hγ1 π
  -- the optimal value is at most `c + κ`
  set κ := (b - a) / (1 - γ) with hκ
  have hopt : optimalValue M γ hM hγ0 hγ1 ≤ fun s => (fun s => Z s + c) s + κ := by
    intro s'
    have := optimalValue_le_div hM hγ0 hγ1 hb s'
    have e : (fun s => Z s + c) s' + κ = b / (1 - γ) := by
      simp only [Z, zero_add, hc, hκ]
      field_simp
      ring
    change _ ≤ (fun s => Z s + c) s' + κ
    rw [e]
    exact this
  have hfix : ∀ n, (bellman M γ)^[n] (optimalValue M γ hM hγ0 hγ1) =
      optimalValue M γ hM hγ0 hγ1 :=
    fun n => Function.iterate_fixed (bellman_optimalValue hM hγ0 hγ1) n
  have hup := iterate_bellman_mono hM hγ0 hopt (H + 1)
  rw [hfix, iterate_bellman_add_const hM] at hup
  have h2 := hup s
  have h3 := hlow s
  have e : γ ^ (H + 1) * (b - a) / (1 - γ) = γ ^ (H + 1) * κ := by rw [hκ, mul_div_assoc]
  rw [e]
  linarith

/-! ### Bellman operators with two actions -/

private theorem bellman_bool {S : Type*} [Fintype S] (M : MDP S Bool ℝ) (γ : ℝ) (V : S → ℝ)
    (s : S) : bellman M γ V s = max (qValue M γ V s false) (qValue M γ V s true) := by
  apply le_antisymm
  · exact sup'_le _ _ fun x _ => by cases x <;> simp
  · exact max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _))

/-! ### The bound is attained -/

/-- **A choice between staying and a chain of $H$ states.** For a natural number $H$, the Markov
decision process on the states $0, 1, \dots, H + 1$ with two actions, stay and go. In the state
$0$, both actions pay $1$; stay leads back to $0$ and go leads to the state $1$. Each state
$1 \le m \le H$ pays $1$ under both actions and leads to $m + 1$, and the state $H + 1$ pays $0$
and stays. So staying pays $1$ at every step, and going pays $1$ for $H + 1$ steps and then $0$
forever. The action go is the Boolean true.

Source: introduced here. -/
noncomputable def chainMDP (H : ℕ) : MDP (Fin (H + 2)) Bool ℝ where
  reward m _ := if (m : ℕ) = H + 1 then 0 else 1
  prob m x j :=
    if (j : ℕ) = (if (m : ℕ) = 0 then (if x then 1 else 0) else min ((m : ℕ) + 1) (H + 1)) then 1
    else 0

-- The next state of the chain.
private def chainNext (H : ℕ) (m : Fin (H + 2)) (x : Bool) : Fin (H + 2) :=
  ⟨if (m : ℕ) = 0 then (if x then 1 else 0) else min ((m : ℕ) + 1) (H + 1), by
    split_ifs <;> omega⟩

private theorem chainMDP_prob (H : ℕ) (m : Fin (H + 2)) (x : Bool) (j : Fin (H + 2)) :
    (chainMDP H).prob m x j = if j = chainNext H m x then 1 else 0 := by
  simp only [chainMDP, chainNext, Fin.ext_iff]

/-- **The chain process is a Markov decision process with transition probabilities.** For a natural
number $H$, in the process on the states $0, 1, \dots, H + 1$ where, from $0$, stay pays $1$ and
leads back to $0$ and go pays $1$ and leads to $1$, each state $1 \le m \le H$ pays $1$ and leads to
$m + 1$, and $H + 1$ pays $0$ and stays, the transition probabilities are nonnegative and sum to $1$
from every state under every action.

Source: derived here. -/
theorem chainMDP_stochastic (H : ℕ) : (chainMDP H).Stochastic := by
  refine ⟨fun m x j => ?_, fun m x => ?_⟩
  · rw [chainMDP_prob]
    split_ifs <;> norm_num
  · simp only [chainMDP_prob, sum_ite_eq', mem_univ, ite_true]

private theorem qValue_chainMDP (H : ℕ) (γ : ℝ) (V : Fin (H + 2) → ℝ) (m : Fin (H + 2))
    (x : Bool) :
    qValue (chainMDP H) γ V m x =
      (if (m : ℕ) = H + 1 then 0 else 1) + γ * V (chainNext H m x) := by
  simp only [qValue, chainMDP_prob, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem chainNext_of_ne (H : ℕ) (m : Fin (H + 2)) (hi : (m : ℕ) ≠ 0) (x : Bool) :
    chainNext H m x = ⟨min ((m : ℕ) + 1) (H + 1), by omega⟩ := by
  simp [chainNext, hi]

-- The optimal values of the chain process over `j` steps.
private theorem finiteHorizonValue_chainMDP (H : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ∀ j, (∀ m : Fin (H + 2), (m : ℕ) ≠ 0 →
        finiteHorizonValue (chainMDP H) γ j m = ∑ t ∈ range (min j (H + 1 - m)), γ ^ t) ∧
      finiteHorizonValue (chainMDP H) γ j 0 = ∑ t ∈ range j, γ ^ t
  | 0 => by simp [finiteHorizonValue_zero]
  | j + 1 => by
    obtain ⟨h1, h0⟩ := finiteHorizonValue_chainMDP H hγ0 j
    rw [finiteHorizonValue_succ]
    refine ⟨fun m hi => ?_, ?_⟩
    · rw [bellman_bool, qValue_chainMDP, qValue_chainMDP]
      simp only [chainNext_of_ne H m hi, max_self]
      rw [h1 _ (by change min ((m : ℕ) + 1) (H + 1) ≠ 0; omega)]
      simp only
      by_cases hH : (m : ℕ) = H + 1
      · simp [hH]
      · simp only [hH, ite_false]
        have hle : (m : ℕ) ≤ H := by omega
        have e1 : min ((m : ℕ) + 1) (H + 1) = (m : ℕ) + 1 := by omega
        have e2 : min (j + 1) (H + 1 - (m : ℕ)) = min j (H + 1 - ((m : ℕ) + 1)) + 1 := by omega
        rw [e1, e2, geom_sum_succ]
        ring
    · rw [bellman_bool, qValue_chainMDP, qValue_chainMDP]
      have hn : chainNext H 0 false = 0 := by ext; simp [chainNext]
      have hn' : chainNext H 0 true = ⟨1, by omega⟩ := by ext; simp [chainNext]
      rw [hn, h0, hn', h1 _ (by change (1 : ℕ) ≠ 0; omega)]
      have hsub : ∑ t ∈ range (min j (H + 1 - 1)), γ ^ t ≤ ∑ t ∈ range j, γ ^ t :=
        sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
          fun t _ _ => pow_nonneg hγ0 t
      have h00 : ((0 : Fin (H + 2)) : ℕ) = 0 := rfl
      simp only [h00, show (0 : ℕ) ≠ H + 1 by omega, ite_false]
      rw [max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left hsub hγ0]), geom_sum_succ]
      ring

/-- **The bound is attained: in the chain process with $0 \le \gamma < 1$, the policy that goes
is greedy for the optimal value over $H$ steps and loses exactly $\gamma^{H+1} / (1 - \gamma)$ at
the start.** For a natural number $H$, consider the process on the states $0, 1, \dots, H + 1$
where, from $0$, stay pays $1$ and leads back to $0$ and go pays $1$ and leads to $1$, each state
$1 \le m \le H$ pays $1$ and leads to $m + 1$, and $H + 1$ pays $0$ and stays; its rewards lie in
$[0, 1]$. Let $0 \le \gamma < 1$, let $V_H$ be its optimal value over $H$ steps with no terminal
value, $V^*$ its optimal value and $V^\pi$ the value of the policy $\pi$ that plays go in every
state. Then:

1. $\pi$ is greedy for $V_H$: in every state $s$, $\pi(s)$ maximizes
   $r(s, x) + \gamma \sum_{s'} P(s, x, s') V_H(s')$;
2. $V^*(0) = V^\pi(0) + \gamma^{H+1} / (1 - \gamma)$.

Source: derived here. -/
theorem chainMDP_loss (H : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyBellman (chainMDP H) γ (fun _ => true) (finiteHorizonValue (chainMDP H) γ H) =
      bellman (chainMDP H) γ (finiteHorizonValue (chainMDP H) γ H) ∧
    optimalValue (chainMDP H) γ (chainMDP_stochastic H) hγ0 hγ1 0 =
      policyValue (chainMDP H) γ (chainMDP_stochastic H) hγ0 hγ1 (fun _ => true) 0 +
        γ ^ (H + 1) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hγne : γ ≠ 1 := by linarith
  obtain ⟨h1, h0⟩ := finiteHorizonValue_chainMDP H hγ0 H
  have hn0 : chainNext H 0 false = 0 := by ext; simp [chainNext]
  have hn1 : chainNext H 0 true = ⟨1, by omega⟩ := by ext; simp [chainNext]
  have h00 : ((0 : Fin (H + 2)) : ℕ) = 0 := rfl
  have hr0 : ((0 : Fin (H + 2)) : ℕ) ≠ H + 1 := by rw [h00]; omega
  refine ⟨?_, ?_⟩
  · funext m
    simp only [policyBellman]
    rw [bellman_bool]
    by_cases hi : (m : ℕ) = 0
    · have hi0 : m = 0 := Fin.ext hi
      subst hi0
      rw [qValue_chainMDP, qValue_chainMDP, hn0, hn1, h0, h1 _ (by simp)]
      simp
    · rw [qValue_chainMDP, qValue_chainMDP, chainNext_of_ne H m hi, chainNext_of_ne H m hi,
        max_self]
  · -- the value of the policy that goes
    set U : Fin (H + 2) → ℝ := fun m => ∑ t ∈ range (H + 1 - m), γ ^ t with hU
    have hstep : ∀ m : Fin (H + 2), (m : ℕ) ≠ 0 →
        (if (m : ℕ) = H + 1 then (0 : ℝ) else 1) + γ * U ⟨min ((m : ℕ) + 1) (H + 1), by omega⟩ =
          U m := by
      intro m hi
      simp only [hU]
      by_cases hH : (m : ℕ) = H + 1
      · simp [hH]
      · rw [ite_eq_right hH]
        have e1 : min ((m : ℕ) + 1) (H + 1) = (m : ℕ) + 1 := by omega
        have e2 : H + 1 - (m : ℕ) = H + 1 - ((m : ℕ) + 1) + 1 := by omega
        simp only [e1]
        rw [e2, geom_sum_succ]
        ring
    have hpv : U = policyValue (chainMDP H) γ (chainMDP_stochastic H) hγ0 hγ1 (fun _ => true) := by
      refine eq_policyValue_of_policyBellman_eq (chainMDP_stochastic H) hγ0 hγ1 _ ?_
      funext m
      simp only [policyBellman]
      rw [qValue_chainMDP]
      by_cases hi : (m : ℕ) = 0
      · have hi0 : m = 0 := Fin.ext hi
        subst hi0
        rw [hn1, ite_eq_right hr0]
        simp only [hU, h00, Nat.sub_zero]
        rw [geom_sum_succ]
        simp only [show H + 1 - 1 = H by omega]
        ring
      · rw [chainNext_of_ne H m hi]
        exact hstep m hi
    -- the optimal value
    set V : Fin (H + 2) → ℝ := fun m => if (m : ℕ) = 0 then 1 / (1 - γ) else U m with hV
    have hgeo : ∀ n, ∑ t ∈ range n, γ ^ t = (1 - γ ^ n) / (1 - γ) := by
      intro n
      rw [geom_sum_eq hγne]
      field_simp
      ring
    have hUle : U ⟨1, by omega⟩ ≤ 1 / (1 - γ) := by
      simp only [hU, hgeo]
      have : 0 ≤ γ ^ (H + 1 - 1) := pow_nonneg hγ0 _
      rw [div_le_div_iff_of_pos_right h1γ]
      linarith
    have hov : V = optimalValue (chainMDP H) γ (chainMDP_stochastic H) hγ0 hγ1 := by
      refine eq_optimalValue_of_bellman_eq (chainMDP_stochastic H) hγ0 hγ1 ?_
      funext m
      rw [bellman_bool, qValue_chainMDP, qValue_chainMDP]
      by_cases hi : (m : ℕ) = 0
      · have hi0 : m = 0 := Fin.ext hi
        subst hi0
        rw [hn0, hn1, ite_eq_right hr0]
        simp only [hV, h00, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false]
        have e : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp; ring
        rw [e, max_eq_left]
        nlinarith [mul_le_mul_of_nonneg_left hUle hγ0]
      · simp only [chainNext_of_ne H m hi, max_self]
        have hne : ((⟨min ((m : ℕ) + 1) (H + 1), by omega⟩ : Fin (H + 2)) : ℕ) ≠ 0 := by
          simp only
          omega
        simp only [hV, hi, hne, ite_false]
        exact hstep m hi
    rw [← hpv, ← hov]
    simp only [hV, hU, h00, ite_true, Nat.sub_zero, hgeo]
    field_simp
    ring

/-! ### A longer horizon can be worse -/

/-- **A choice between staying and a delayed bonus.** The Markov decision process on the states
$0, 1, 2$ with two actions, stay and go. In the state $0$, stay pays $1$ and leads back to $0$,
and go pays $0$ and leads to $1$. The state $1$ pays $13/4$ under both actions and leads to $2$,
and the state $2$ pays $0$ and stays. The action go is the Boolean true.

Source: introduced here. -/
noncomputable def delayedBonusMDP : MDP (Fin 3) Bool ℝ where
  reward m x := if (m : ℕ) = 0 then (if x then 0 else 1) else if (m : ℕ) = 1 then 13 / 4 else 0
  prob m x j := if (j : ℕ) = (if (m : ℕ) = 0 then (if x then 1 else 0) else 2) then 1 else 0

/-- **The process with a delayed bonus is a Markov decision process with transition
probabilities.** In the process on the states $0, 1, 2$ where, from $0$, stay pays $1$ and leads
back to $0$ and go pays $0$ and leads to $1$, the state $1$ pays $13/4$ and leads to $2$, and $2$
pays $0$ and stays, the transition probabilities are nonnegative and sum to $1$ from every state
under every action.

Source: derived here. -/
theorem delayedBonusMDP_stochastic : delayedBonusMDP.Stochastic := by
  refine ⟨fun m x j => ?_, fun m x => ?_⟩
  · simp only [delayedBonusMDP]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]
    fin_cases m <;> cases x <;> simp [delayedBonusMDP]

private theorem qValue_delayedBonusMDP (γ : ℝ) (V : Fin 3 → ℝ) :
    qValue delayedBonusMDP γ V 0 false = 1 + γ * V 0 ∧
      qValue delayedBonusMDP γ V 0 true = γ * V 1 ∧
      (∀ x, qValue delayedBonusMDP γ V 1 x = 13 / 4 + γ * V 2) ∧
      ∀ x, qValue delayedBonusMDP γ V 2 x = γ * V 2 := by
  refine ⟨?_, ?_, fun x => ?_, fun x => ?_⟩ <;>
    (try cases x) <;> simp [qValue, delayedBonusMDP, Fin.sum_univ_three]

-- The optimal values of the process with a delayed bonus over `j` steps, for `γ = 1/2`.
private theorem finiteHorizonValue_delayedBonusMDP :
    ∀ j, finiteHorizonValue delayedBonusMDP (1 / 2) j 2 = 0 ∧
      (1 ≤ j → finiteHorizonValue delayedBonusMDP (1 / 2) j 1 = 13 / 4) ∧
      (2 ≤ j → 13 / 8 ≤ finiteHorizonValue delayedBonusMDP (1 / 2) j 0) ∧
      0 ≤ finiteHorizonValue delayedBonusMDP (1 / 2) j 0
  | 0 => by simp [finiteHorizonValue_zero]
  | j + 1 => by
    obtain ⟨h2, h1, h0, h0'⟩ := finiteHorizonValue_delayedBonusMDP j
    obtain ⟨q0f, q0t, q1, q2⟩ :=
      qValue_delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) j)
    rw [finiteHorizonValue_succ]
    refine ⟨?_, fun _ => ?_, fun hj => ?_, ?_⟩
    · rw [bellman_bool, q2, q2, h2]
      norm_num
    · rw [bellman_bool, q1, q1, h2]
      norm_num
    · rw [bellman_bool, q0f, q0t, h1 (by omega)]
      exact le_max_of_le_right (by norm_num)
    · rw [bellman_bool, q0f]
      exact le_max_of_le_left (by linarith)

-- The value at the start of a policy of the process with a delayed bonus, for `γ = 1/2`.
private theorem policyValue_delayedBonusMDP (π : Fin 3 → Bool) :
    policyValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
      π 0 = if π 0 then 13 / 8 else 2 := by
  have h := policyBellman_policyValue delayedBonusMDP_stochastic (γ := 1 / 2) (by norm_num)
    (by norm_num) π
  obtain ⟨q0f, q0t, q1, q2⟩ := qValue_delayedBonusMDP (1 / 2)
    (policyValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num) π)
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [policyBellman] at e0 e1 e2
  rw [q1] at e1
  rw [q2] at e2
  cases hπ : π 0
  · rw [hπ, q0f] at e0
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · rw [hπ, q0t] at e0
    simp only [ite_true]
    linarith

/-- **In the process with a delayed bonus and the discount $1/2$, the receding-horizon rule is
optimal at the start with the horizon $1$, loses $3/8$ there with the horizon $2$, and is optimal
there again with every horizon $h \ge 3$.** Consider the process on the states $0, 1, 2$ where, from
$0$, stay pays $1$ and leads back to $0$ and go pays $0$ and leads to $1$, the state $1$ pays $13/4$
and leads to $2$, and $2$ pays $0$ and stays; let $\gamma = 1/2$. Let $V_H$ be its optimal value
over $H$ steps with no terminal value, $V^*$ its optimal value, and $V^\pi$ the value of a
deterministic stationary policy $\pi$; the rule with the horizon $h = H + 1$ is a policy greedy for
$V_H$, whose action in every state $s$ maximizes
$r(s, x) + \frac{1}{2} \sum_{s'} P(s, x, s') V_H(s')$. Then $V^*(0) = 2$, and for every
deterministic stationary policy $\pi$:

1. if $\pi$ is greedy for $V_0$, then $V^\pi(0) = V^*(0)$;
2. if $\pi$ is greedy for $V_1$, then $V^*(0) = V^\pi(0) + 3/8$;
3. if $\pi$ is greedy for $V_H$ with $H \ge 2$, then $V^\pi(0) = V^*(0)$.

Source: derived here. -/
theorem delayedBonusMDP_horizons (π : Fin 3 → Bool) :
    optimalValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
        0 = 2 ∧
    (policyBellman delayedBonusMDP (1 / 2) π (finiteHorizonValue delayedBonusMDP (1 / 2) 0) =
        bellman delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) 0) →
      policyValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
        π 0 =
      optimalValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
        0) ∧
    (policyBellman delayedBonusMDP (1 / 2) π (finiteHorizonValue delayedBonusMDP (1 / 2) 1) =
        bellman delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) 1) →
      optimalValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
        0 =
      policyValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
        π 0 + 3 / 8) ∧
    ∀ H, 2 ≤ H →
      policyBellman delayedBonusMDP (1 / 2) π (finiteHorizonValue delayedBonusMDP (1 / 2) H) =
        bellman delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) H) →
      policyValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
        π 0 =
      optimalValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
        0 := by
  -- the optimal value
  have hov : optimalValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num)
      (by norm_num) 0 = 2 := by
    have h := eq_optimalValue_of_bellman_eq delayedBonusMDP_stochastic (γ := 1 / 2)
      (by norm_num) (by norm_num) (V := ![2, 13 / 4, 0]) (by
        obtain ⟨q0f, q0t, q1, q2⟩ := qValue_delayedBonusMDP (1 / 2) ![2, 13 / 4, 0]
        have e0 : bellman delayedBonusMDP (1 / 2) ![2, 13 / 4, 0] 0 = ![2, 13 / 4, 0] 0 := by
          rw [bellman_bool, q0f, q0t]
          norm_num
        have e1 : bellman delayedBonusMDP (1 / 2) ![2, 13 / 4, 0] 1 = ![2, 13 / 4, 0] 1 := by
          rw [bellman_bool, q1, q1]
          norm_num
        have e2 : bellman delayedBonusMDP (1 / 2) ![2, 13 / 4, 0] 2 = ![2, 13 / 4, 0] 2 := by
          rw [bellman_bool, q2, q2]
          norm_num
        funext m
        fin_cases m
        · exact e0
        · exact e1
        · exact e2)
    rw [← h]
    rfl
  -- a policy greedy for a function with the action stay strictly better at the start stays there
  have hstay : ∀ W : Fin 3 → ℝ, qValue delayedBonusMDP (1 / 2) W 0 true <
      qValue delayedBonusMDP (1 / 2) W 0 false →
      policyBellman delayedBonusMDP (1 / 2) π W = bellman delayedBonusMDP (1 / 2) W →
        π 0 = false := by
    intro W hlt hπ
    have e := congrFun hπ 0
    simp only [policyBellman] at e
    rw [bellman_bool] at e
    cases h : π 0
    · rfl
    · rw [h] at e
      have := le_max_left (qValue delayedBonusMDP (1 / 2) W 0 false)
        (qValue delayedBonusMDP (1 / 2) W 0 true)
      rw [← e] at this
      linarith
  have hpv := policyValue_delayedBonusMDP π
  refine ⟨hov, fun hπ => ?_, fun hπ => ?_, fun H hH hπ => ?_⟩
  · obtain ⟨q0f, q0t, -, -⟩ :=
      qValue_delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) 0)
    have hs := hstay _ (by rw [q0f, q0t]; simp [finiteHorizonValue_zero]) hπ
    rw [hpv, hov, hs]
    simp
  · obtain ⟨q0f, q0t, -, -⟩ :=
      qValue_delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) 1)
    obtain ⟨h2, h1, -, -⟩ := finiteHorizonValue_delayedBonusMDP 1
    have hV0 : finiteHorizonValue delayedBonusMDP (1 / 2) 1 0 = 1 := by
      rw [finiteHorizonValue_succ, bellman_bool]
      obtain ⟨p0f, p0t, -, -⟩ :=
        qValue_delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) 0)
      rw [p0f, p0t]
      simp [finiteHorizonValue_zero]
    have hgo : π 0 = true := by
      have e := congrFun hπ 0
      simp only [policyBellman] at e
      rw [bellman_bool, q0f, q0t, hV0, h1 le_rfl] at e
      cases h : π 0
      · rw [h, q0f, hV0] at e
        rw [max_eq_right (by norm_num)] at e
        norm_num at e
      · rfl
    rw [hpv, hov, hgo]
    norm_num
  · obtain ⟨q0f, q0t, -, -⟩ :=
      qValue_delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) H)
    obtain ⟨-, h1, h0, -⟩ := finiteHorizonValue_delayedBonusMDP H
    have hs := hstay _ (by rw [q0f, q0t, h1 (by omega)]; linarith [h0 hH]) hπ
    rw [hpv, hov, hs]
    simp

end Cslib.Algorithms.Lean.MarkovDecision.RecedingHorizon
