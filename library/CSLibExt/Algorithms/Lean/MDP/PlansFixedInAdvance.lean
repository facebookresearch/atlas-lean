/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plans fixed in advance

A plan is a sequence of actions chosen before any state after the start is seen; the start state
is given. How much worse than the best policy, which sees every state before it acts, can the
best plan of $n$ steps be? With $k$ actions, nonnegative rewards and a discount $\gamma \ge 0$,
some plan is worth at least the optimal value for the discount $\gamma / k$; so with rewards in
$[0, 1]$ some plan loses at most $\sum_{t < n} \gamma^t (1 - k^{-t})$; one process attains both
bounds for every $n$, every $\gamma \ge 0$ and every $k \ge 1$.

**Setting.** $M$ is a Markov decision process with finitely many states, a finite nonempty set
of $k$ actions, rewards $r(s, a)$ and transition probabilities that are nonnegative and sum to
one. A deterministic policy takes the action $\pi_j(s)$ in the state $s$ with $j$ steps left, and
$V^\beta_\pi(n, s)$ is its expected discounted return over $n$ steps from $s$ for a discount
$\beta$. A plan $a$ is the policy that takes the action $a_j$ with $j$ steps left in every
state. $V^*_\beta(n, s)$ is the optimal value over $n$ steps (backward recursion with the value
$0$ when no step is left).

* `exists_plan_ge`: for $r \ge 0$, $\gamma \ge 0$, every $n$ and every start state $s$, every
  policy $\pi$ has a plan $a$ with $V^{\gamma/k}_\pi(n, s) \le V^\gamma_a(n, s)$, and some plan
  $a$ has $V^*_{\gamma/k}(n, s) \le V^\gamma_a(n, s)$.
* `exists_plan_add_ge`: for $0 \le r \le 1$, $\gamma \ge 0$, every $n$ and every start state $s$,
  some plan $a$ has $V^*_\gamma(n, s) \le V^\gamma_a(n, s) + \sum_{t < n} \gamma^t (1 - k^{-t})$.
* `matchingMDP`, `matchingMDP_stochastic`: the matching process, whose states are the actions
  $c$ and a dead state; in the state $c$ the action $c$ pays $1$ and leads to a state drawn
  uniformly from the actions, any other action pays $0$ and leads to the dead state.
* `finiteHorizonValue_matchingMDP`: for $k \ge 1$ and $\gamma \ge 0$ its optimal value over $n$
  steps from $c$ is $\sum_{t < n} \gamma^t$.
* `finiteHorizonPolicyValue_matchingMDP`: for every real $\gamma$, a plan with $a_n = c$ is worth
  $\sum_{t < n} (\gamma / k)^t$ from $c$ over $n$ steps, and a plan with $a_n \ne c$ is worth
  $0$.
* `isGreatest_plan_matchingMDP`: for $k \ge 1$ and $\gamma \ge 0$, the largest value of a plan from
  $c$ over $n$ steps is $V^*_{\gamma/k}(n, c)$, and $V^*_\gamma(n, c)$ exceeds it by
  $\sum_{t < n} \gamma^t (1 - k^{-t})$.

**Reading.** In the lower bound of the first theorem, the weight $\gamma^t$ of the step $t$
falls by the factor $k^{-t}$. With $\gamma = 1$, $k = 2$ actions and $n = 3$ steps, the matching
process has the optimal value $3$ and the largest value of a plan $7/4$ (tests). With one action
the bound of the second theorem is $0$ (tests).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.PlansFixedInAdvance

open Finset Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

/-! ### Plans as finite sequences and their mean value -/

-- Value of a plan given as a finite sequence, the entry `i` being the action taken with `i + 1`
-- steps left.
private noncomputable def finPlanValue {S A : Type*} [Fintype S] (M : MDP S A ℝ) (γ : ℝ) :
    (n : ℕ) → (Fin n → A) → S → ℝ
  | 0, _ => fun _ => 0
  | n + 1, p => fun s => qValue M γ (finPlanValue M γ n (Fin.init p)) s (p (Fin.last n))

-- The value of a plan given as a sequence indexed by the steps left is that of its finite part.
private theorem finiteHorizonPolicyValue_eq_finPlanValue {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (a : ℕ → A) :
    ∀ n, finiteHorizonPolicyValue M γ (fun j _ => a j) n =
      finPlanValue M γ n (fun m : Fin n => a (m + 1))
  | 0 => rfl
  | n + 1 => by
    funext s
    change qValue M γ (finiteHorizonPolicyValue M γ (fun j _ => a j) n) s (a (n + 1)) = _
    rw [finiteHorizonPolicyValue_eq_finPlanValue M γ a n]
    rfl

-- A finite sequence of actions extended to all numbers of steps left.
private noncomputable def planOf {A : Type*} [Nonempty A] {n : ℕ} (p : Fin n → A) : ℕ → A :=
  fun j => if h : j - 1 < n then p ⟨j - 1, h⟩ else Classical.arbitrary A

private theorem planOf_spec {A : Type*} [Nonempty A] {n : ℕ} (p : Fin n → A) :
    (fun m : Fin n => planOf p (m + 1)) = p := by
  funext i
  simp [planOf]

-- Mean value of a plan drawn uniformly at random, by its recursion on the number of steps.
private noncomputable def meanValue {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A ℝ)
    (γ : ℝ) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun s => (Fintype.card A : ℝ)⁻¹ * ∑ b, qValue M γ (meanValue M γ n) s b

-- The one-step value is affine in the value function: summing over plans commutes with it.
private theorem sum_qValue_finPlanValue {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A ℝ)
    (γ : ℝ) (n : ℕ)
    (hn : ∀ s', ∑ p : Fin n → A, finPlanValue M γ n p s' =
      (Fintype.card A : ℝ) ^ n * meanValue M γ n s') (s : S) (b : A) :
    ∑ p : Fin n → A, qValue M γ (finPlanValue M γ n p) s b =
      (Fintype.card A : ℝ) ^ n * qValue M γ (meanValue M γ n) s b := by
  simp only [qValue, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, hn]
  rw [mul_add]
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun s' _ => by ring

-- The values of all plans of `n` steps add up to `k ^ n` times the mean value.
private theorem sum_finPlanValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A ℝ) (γ : ℝ) :
    ∀ n s, ∑ p : Fin n → A, finPlanValue M γ n p s =
      (Fintype.card A : ℝ) ^ n * meanValue M γ n s
  | 0, s => by simp [finPlanValue, meanValue]
  | n + 1, s => by
    have hk : (Fintype.card A : ℝ) ≠ 0 := by positivity
    rw [← (Fin.snocEquiv fun _ => A).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, finPlanValue, Fin.init_snoc, Fin.snoc_last]
    simp only [sum_qValue_finPlanValue M γ n (sum_finPlanValue M γ n) s]
    rw [← mul_sum]
    simp only [meanValue]
    field_simp
    ring

-- Some plan that starts with the action `b` is worth at least the one-step value of the mean.
private theorem exists_finPlanValue_snoc_ge {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A ℝ) (γ : ℝ) (n : ℕ) (s : S) (b : A) :
    ∃ p : Fin n → A, qValue M γ (meanValue M γ n) s b ≤
      finPlanValue M γ (n + 1) (Fin.snoc p b) s := by
  have key : ∑ _p : Fin n → A, qValue M γ (meanValue M γ n) s b ≤
      ∑ p : Fin n → A, finPlanValue M γ (n + 1) (Fin.snoc p b) s := by
    simp only [finPlanValue, Fin.init_snoc, Fin.snoc_last]
    rw [sum_qValue_finPlanValue M γ n (sum_finPlanValue M γ n) s b]
    simp [sum_const, card_univ, Fintype.card_fin]
  obtain ⟨p, -, hp⟩ := exists_le_of_sum_le univ_nonempty key
  exact ⟨p, hp⟩

/-! ### Lower bound on the mean value -/

-- With nonnegative rewards, the mean value is nonnegative and at least `1 / k` times the value of
-- any policy for the discount `γ / k`.
private theorem meanValue_bounds {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) (hr : ∀ s a, 0 ≤ M.reward s a) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : ℕ → S → A) :
    ∀ n s, 0 ≤ meanValue M γ n s ∧
      (Fintype.card A : ℝ)⁻¹ * finiteHorizonPolicyValue M (γ / Fintype.card A) π n s ≤
        meanValue M γ n s
  | 0, s => by simp [meanValue, finiteHorizonPolicyValue]
  | n + 1, s => by
    have ih := meanValue_bounds hM hr hγ π n
    have hk : (0 : ℝ) < Fintype.card A := by positivity
    have hq0 : ∀ b, 0 ≤ qValue M γ (meanValue M γ n) s b := fun b =>
      add_nonneg (hr s b) (mul_nonneg hγ (sum_nonneg fun s' _ =>
        mul_nonneg (hM.1 s b s') (ih s').1))
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun b _ => hq0 b), ?_⟩
    have hscale : qValue M (γ / Fintype.card A) (finiteHorizonPolicyValue M
        (γ / Fintype.card A) π n) s (π (n + 1) s) = qValue M γ (fun s' =>
          (Fintype.card A : ℝ)⁻¹ * finiteHorizonPolicyValue M (γ / Fintype.card A) π n s') s
          (π (n + 1) s) := by
      simp only [qValue, mul_sum]
      congr 1
      refine sum_congr rfl fun s' _ => ?_
      ring
    have hmono := qValue_mono hM hγ (fun s' => (ih s').2) s (π (n + 1) s)
    have hsingle : qValue M γ (meanValue M γ n) s (π (n + 1) s) ≤
        ∑ b, qValue M γ (meanValue M γ n) s b :=
      single_le_sum (fun b _ => hq0 b) (mem_univ _)
    change (Fintype.card A : ℝ)⁻¹ * qValue M (γ / Fintype.card A)
      (finiteHorizonPolicyValue M (γ / Fintype.card A) π n) s (π (n + 1) s) ≤
        (Fintype.card A : ℝ)⁻¹ * ∑ b, qValue M γ (meanValue M γ n) s b
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (hmono.trans hsingle) (by positivity)

/-! ### Plans against policies -/

/-- **With nonnegative rewards, $k$ actions and a discount $\gamma \ge 0$, every deterministic
policy has a plan, a sequence of actions chosen in advance from a given start state without seeing
the later states, that is worth at least the value of the policy for the discount $\gamma / k$, and
some plan is worth at least the optimal value for that discount.** Let $M$ be a Markov decision
process with a finite set of states, a finite nonempty set of $k$ actions, rewards $r(s, a) \ge 0$
and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$\gamma \ge 0$. A deterministic policy $\pi$ takes the action $\pi_j(s)$ in the state $s$ with $j$
steps left; its return over $n$ steps from $s$ for a discount $\beta$ is given by
$V^\beta_\pi(0, s) = 0$ and
$V^\beta_\pi(j + 1, s) = r(s, b) + \beta \sum_{s'} P(s, b, s') V^\beta_\pi(j, s')$ with
$b = \pi_{j+1}(s)$. A plan is a sequence $a = (a_j)_{j \ge 1}$ of actions, and $V^\beta_a$ is the
return of the policy that takes $a_j$ with $j$ steps left in every state. $V^*_\beta(n, s)$ is the
optimal value over $n$ steps, by backward recursion from the value $0$. Then for every number of
steps $n$ and every start state $s$:

1. for every deterministic policy $\pi$ there is a plan $a$ with
   $V^{\gamma/k}_\pi(n, s) \le V^\gamma_a(n, s)$;
2. there is a plan $a$ with $V^*_{\gamma/k}(n, s) \le V^\gamma_a(n, s)$.

Source: derived here. -/
theorem exists_plan_ge {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) (hr : ∀ s a, 0 ≤ M.reward s a) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (s : S) :
    (∀ π : ℕ → S → A, ∃ a : ℕ → A,
      finiteHorizonPolicyValue M (γ / Fintype.card A) π n s ≤
        finiteHorizonPolicyValue M γ (fun j _ => a j) n s) ∧
    ∃ a : ℕ → A, finiteHorizonValue M (γ / Fintype.card A) n s ≤
      finiteHorizonPolicyValue M γ (fun j _ => a j) n s := by
  have hpol : ∀ π : ℕ → S → A, ∃ a : ℕ → A,
      finiteHorizonPolicyValue M (γ / Fintype.card A) π n s ≤
        finiteHorizonPolicyValue M γ (fun j _ => a j) n s := by
    intro π
    cases n with
    | zero => exact ⟨fun _ => Classical.arbitrary A, le_rfl⟩
    | succ m =>
      have hk : (0 : ℝ) < Fintype.card A := by positivity
      obtain ⟨p, hp⟩ := exists_finPlanValue_snoc_ge M γ m s (π (m + 1) s)
      refine ⟨planOf (Fin.snoc p (π (m + 1) s)), ?_⟩
      rw [finiteHorizonPolicyValue_eq_finPlanValue, planOf_spec]
      refine le_trans ?_ hp
      have hb := (meanValue_bounds hM hr hγ π m)
      have hmono : qValue M γ (fun s' => (Fintype.card A : ℝ)⁻¹ *
          finiteHorizonPolicyValue M (γ / Fintype.card A) π m s') s (π (m + 1) s) ≤
            qValue M γ (meanValue M γ m) s (π (m + 1) s) :=
        qValue_mono hM hγ (fun s' => (hb s').2) s _
      refine le_trans (le_of_eq ?_) hmono
      change qValue M (γ / Fintype.card A) (finiteHorizonPolicyValue M
        (γ / Fintype.card A) π m) s (π (m + 1) s) = _
      simp only [qValue, mul_sum]
      congr 1
      refine sum_congr rfl fun s' _ => ?_
      ring
  refine ⟨hpol, ?_⟩
  obtain ⟨a, ha⟩ := hpol (finiteHorizonGreedy M (γ / Fintype.card A))
  exact ⟨a, by rwa [finiteHorizonGreedy_value] at ha⟩

/-! ### The loss of the best plan -/

-- With rewards at most one and a nonnegative discount, a return over `n` steps is at most the
-- geometric sum.
private theorem finiteHorizonPolicyValue_le_geom {S A : Type*} [Fintype S] {M : MDP S A ℝ}
    (hM : M.Stochastic) (hr1 : ∀ s a, M.reward s a ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (π : ℕ → S → A) :
    ∀ n s, finiteHorizonPolicyValue M β π n s ≤ ∑ t ∈ range n, β ^ t
  | 0, s => by simp [finiteHorizonPolicyValue]
  | n + 1, s => by
    have ih := finiteHorizonPolicyValue_le_geom hM hr1 hβ π n
    change M.reward s (π (n + 1) s) +
      β * ∑ s', M.prob s (π (n + 1) s) s' * finiteHorizonPolicyValue M β π n s' ≤ _
    rw [geom_sum_succ]
    have hsum : ∑ s', M.prob s (π (n + 1) s) s' * finiteHorizonPolicyValue M β π n s' ≤
        ∑ t ∈ range n, β ^ t := by
      calc ∑ s', M.prob s (π (n + 1) s) s' * finiteHorizonPolicyValue M β π n s'
          ≤ ∑ s', M.prob s (π (n + 1) s) s' * ∑ t ∈ range n, β ^ t :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih s') (hM.1 _ _ _)
        _ = ∑ t ∈ range n, β ^ t := by rw [← sum_mul, hM.2, one_mul]
    nlinarith [hr1 s (π (n + 1) s), mul_le_mul_of_nonneg_left hsum hβ]

-- With rewards in `[0, 1]`, the return of a policy for the discount `γ` exceeds its return for
-- the discount `β ≤ γ` by at most the difference of the geometric sums.
private theorem finiteHorizonPolicyValue_le_add {S A : Type*} [Fintype S] {M : MDP S A ℝ}
    (hM : M.Stochastic) (hr1 : ∀ s a, M.reward s a ≤ 1) {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (π : ℕ → S → A) :
    ∀ n s, finiteHorizonPolicyValue M γ π n s ≤ finiteHorizonPolicyValue M β π n s +
      (∑ t ∈ range n, γ ^ t - ∑ t ∈ range n, β ^ t)
  | 0, s => by simp [finiteHorizonPolicyValue]
  | n + 1, s => by
    have ih := finiteHorizonPolicyValue_le_add hM hr1 hβ hβγ π n
    have hgeo := finiteHorizonPolicyValue_le_geom hM hr1 hβ π n
    set b := π (n + 1) s
    change M.reward s b + γ * ∑ s', M.prob s b s' * finiteHorizonPolicyValue M γ π n s' ≤
      M.reward s b + β * ∑ s', M.prob s b s' * finiteHorizonPolicyValue M β π n s' + _
    rw [geom_sum_succ, geom_sum_succ]
    have hY : ∑ s', M.prob s b s' * finiteHorizonPolicyValue M β π n s' ≤
        ∑ t ∈ range n, β ^ t := by
      calc ∑ s', M.prob s b s' * finiteHorizonPolicyValue M β π n s'
          ≤ ∑ s', M.prob s b s' * ∑ t ∈ range n, β ^ t :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hgeo s') (hM.1 _ _ _)
        _ = ∑ t ∈ range n, β ^ t := by rw [← sum_mul, hM.2, one_mul]
    have h1 : ∑ s', M.prob s b s' * finiteHorizonPolicyValue M γ π n s' ≤
        ∑ s', M.prob s b s' * finiteHorizonPolicyValue M β π n s' +
          (∑ t ∈ range n, γ ^ t - ∑ t ∈ range n, β ^ t) := by
      calc ∑ s', M.prob s b s' * finiteHorizonPolicyValue M γ π n s'
          ≤ ∑ s', M.prob s b s' * (finiteHorizonPolicyValue M β π n s' +
              (∑ t ∈ range n, γ ^ t - ∑ t ∈ range n, β ^ t)) :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih s') (hM.1 _ _ _)
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hM.2 s b, one_mul]
    have hγ : 0 ≤ γ := hβ.trans hβγ
    nlinarith [mul_le_mul_of_nonneg_left h1 hγ, mul_le_mul_of_nonneg_left hY (sub_nonneg.2 hβγ)]

/-- **With rewards in $[0, 1]$, $k$ actions and a discount $\gamma \ge 0$, some plan, a sequence of
actions chosen in advance from a given start state without seeing the later states, loses at most
$\sum_{t < n} \gamma^t (1 - k^{-t})$ against the optimal value over $n$ steps.** Let $M$ be a Markov
decision process with a finite set of states, a finite nonempty set of $k$ actions, rewards
$0 \le r(s, a) \le 1$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$
over $s'$, and let $\gamma \ge 0$. A plan is a sequence $a = (a_j)_{j \ge 1}$ of actions, and
$V^\gamma_a(n, s)$ is the expected discounted return over $n$ steps from $s$ of the policy that
takes $a_j$ with $j$ steps left in every state: $V^\gamma_a(0, s) = 0$ and
$V^\gamma_a(j + 1, s) = r(s, a_{j+1}) + \gamma \sum_{s'} P(s, a_{j+1}, s') V^\gamma_a(j, s')$.
$V^*_\gamma(n, s)$ is the optimal value over $n$ steps, by backward recursion from the value $0$.
Then for every number of steps $n$ and every start state $s$ there is a plan $a$ with
$$V^*_\gamma(n, s) \le V^\gamma_a(n, s) + \sum_{t < n} \gamma^t (1 - k^{-t}).$$

Source: derived here. -/
theorem exists_plan_add_ge {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) (hr0 : ∀ s a, 0 ≤ M.reward s a) (hr1 : ∀ s a, M.reward s a ≤ 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (s : S) :
    ∃ a : ℕ → A, finiteHorizonValue M γ n s ≤ finiteHorizonPolicyValue M γ (fun j _ => a j) n s +
      ∑ t ∈ range n, γ ^ t * (1 - ((Fintype.card A : ℝ)⁻¹) ^ t) := by
  have hk : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hβ : 0 ≤ γ / Fintype.card A := div_nonneg hγ (by positivity)
  have hβγ : γ / Fintype.card A ≤ γ := div_le_self hγ hk
  obtain ⟨a, ha⟩ := (exists_plan_ge hM hr0 hγ n s).1 (finiteHorizonGreedy M γ)
  refine ⟨a, ?_⟩
  have h := finiteHorizonPolicyValue_le_add hM hr1 hβ hβγ (finiteHorizonGreedy M γ) n s
  rw [finiteHorizonGreedy_value] at h
  have hsum : ∑ t ∈ range n, γ ^ t - ∑ t ∈ range n, (γ / Fintype.card A) ^ t =
      ∑ t ∈ range n, γ ^ t * (1 - ((Fintype.card A : ℝ)⁻¹) ^ t) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [div_eq_mul_inv, mul_pow]
    ring
  linarith

/-! ### The matching process -/

/-- **The matching process.** For a finite set $A$ of $k$ actions, the Markov decision process
whose states are the actions $c \in A$ and one more state $\star$, with these rewards and
transitions: in the state $c$, the action $c$ pays $1$ and leads to each state $c' \in A$ with
probability $1/k$; any other action pays $0$ and leads to $\star$; in $\star$ every action pays
$0$ and stays in $\star$. In the state $c$ the right action is $c$, and the next right action is
drawn uniformly. For $k = 0$ there is no action.

Source: introduced here. -/
noncomputable def matchingMDP (A : Type*) [Fintype A] [DecidableEq A] : MDP (Option A) A ℝ where
  reward s a := match s with
    | none => 0
    | some c => if a = c then 1 else 0
  prob s a s' := match s, s' with
    | none, none => 1
    | none, some _ => 0
    | some c, none => if a = c then 0 else 1
    | some c, some _ => if a = c then (Fintype.card A : ℝ)⁻¹ else 0

/-- **The matching process is a Markov decision process with transition probabilities.** For a
finite nonempty set $A$ of $k$ actions, in the matching process (states: the actions $c$ and one
more state $\star$; in the state $c$ the action $c$ pays $1$ and leads to each state $c' \in A$
with probability $1/k$, any other action pays $0$ and leads to $\star$, which pays $0$ and stays)
the transition probabilities are nonnegative and sum to $1$ from every state under every action.

Source: derived here. -/
theorem matchingMDP_stochastic (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    (matchingMDP A).Stochastic := by
  have hk : (Fintype.card A : ℝ) ≠ 0 := by positivity
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · rcases s with _ | c <;> rcases s' with _ | c' <;> simp only [matchingMDP] <;>
      positivity
  · rcases s with _ | c
    · simp [matchingMDP, Fintype.sum_option]
    · by_cases h : a = c <;> simp [matchingMDP, Fintype.sum_option, h, hk]

-- One step of the matching process from the dead state.
private theorem qValue_matchingMDP_none {A : Type*} [Fintype A] [DecidableEq A] (γ : ℝ)
    (V : Option A → ℝ) (a : A) : qValue (matchingMDP A) γ V none a = γ * V none := by
  simp [qValue, matchingMDP, Fintype.sum_option]

-- One step of the matching process from the state `c`.
private theorem qValue_matchingMDP_some {A : Type*} [Fintype A] [DecidableEq A] (γ : ℝ)
    (V : Option A → ℝ) (c a : A) :
    qValue (matchingMDP A) γ V (some c) a =
      if a = c then 1 + γ * ((Fintype.card A : ℝ)⁻¹ * ∑ c', V (some c')) else γ * V none := by
  by_cases h : a = c <;> simp [qValue, matchingMDP, Fintype.sum_option, h, mul_sum]

-- The optimal values of the matching process.
private theorem finiteHorizonValue_matchingMDP_aux {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ n, finiteHorizonValue (matchingMDP A) γ n none = 0 ∧
      ∀ c, finiteHorizonValue (matchingMDP A) γ n (some c) = ∑ t ∈ range n, γ ^ t
  | 0 => by simp [finiteHorizonValue_zero]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := finiteHorizonValue_matchingMDP_aux (A := A) hγ n
    have hk : (Fintype.card A : ℝ) ≠ 0 := by positivity
    rw [finiteHorizonValue_succ]
    refine ⟨?_, fun c => ?_⟩
    · simp only [bellman, qValue_matchingMDP_none, h0, mul_zero, sup'_const]
    · have hq : ∀ a, qValue (matchingMDP A) γ (finiteHorizonValue (matchingMDP A) γ n) (some c) a
          = if a = c then ∑ t ∈ range (n + 1), γ ^ t else 0 := by
        intro a
        rw [qValue_matchingMDP_some, h0, mul_zero]
        simp only [h1, sum_const, card_univ, nsmul_eq_mul, geom_sum_succ]
        split_ifs
        · field_simp
          ring
        · rfl
      have hG : 0 ≤ ∑ t ∈ range (n + 1), γ ^ t := sum_nonneg fun t _ => pow_nonneg hγ t
      simp only [bellman, hq]
      refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
      · split_ifs
        · exact le_rfl
        · exact hG
      · exact le_trans (by simp) (le_sup' _ (mem_univ c))

/-- **In the matching process with a discount $\gamma \ge 0$, the optimal value over $n$ steps
from the state $c$ is $\sum_{t < n} \gamma^t$.** For a finite nonempty set $A$ of $k$ actions, the
matching process has the states $c \in A$ and one more state $\star$; in the state $c$ the action
$c$ pays $1$ and leads to each state $c' \in A$ with probability $1/k$, any other action pays $0$
and leads to $\star$, which pays $0$ and stays. Its optimal value over $n$ steps from $c$, by
backward recursion from the value $0$, is $\sum_{t < n} \gamma^t$ for every $n$ and every
$\gamma \ge 0$.

Source: derived here. -/
theorem finiteHorizonValue_matchingMDP (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (c : A) :
    finiteHorizonValue (matchingMDP A) γ n (some c) = ∑ t ∈ range n, γ ^ t :=
  (finiteHorizonValue_matchingMDP_aux hγ n).2 c

-- The values of a plan in the matching process.
private theorem finiteHorizonPolicyValue_matchingMDP_aux {A : Type*} [Fintype A]
    [DecidableEq A] (γ : ℝ) (a : ℕ → A) :
    ∀ n, finiteHorizonPolicyValue (matchingMDP A) γ (fun j _ => a j) n none = 0 ∧
      ∀ c, finiteHorizonPolicyValue (matchingMDP A) γ (fun j _ => a j) n (some c) =
        if a n = c then ∑ t ∈ range n, (γ / Fintype.card A) ^ t else 0
  | 0 => by simp [finiteHorizonPolicyValue]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := finiteHorizonPolicyValue_matchingMDP_aux γ a n
    refine ⟨?_, fun c => ?_⟩
    · change qValue (matchingMDP A) γ _ none (a (n + 1)) = 0
      rw [qValue_matchingMDP_none, h0, mul_zero]
    · change qValue (matchingMDP A) γ _ (some c) (a (n + 1)) = _
      rw [qValue_matchingMDP_some, h0, mul_zero]
      simp only [h1, sum_ite_eq, mem_univ, ite_true, geom_sum_succ]
      split_ifs
      · ring
      · rfl

/-- **In the matching process, a plan, a sequence of actions chosen in advance from a given start
state without seeing the later states, is worth $\sum_{t < n} (\gamma / k)^t$ from the state $c$
over $n$ steps if its first action is $c$, and $0$ otherwise.** For a finite set $A$ of $k$
actions, the matching process has the states $c \in A$ and one more state $\star$; in the state
$c$ the action $c$ pays $1$ and leads to each state $c' \in A$ with probability $1/k$, any other
action pays $0$ and leads to $\star$, which pays $0$ and stays. A plan is a sequence
$a = (a_j)_{j \ge 1}$ of actions, $a_j$ taken with $j$ steps left in every state, and
$V^\gamma_a(n, s)$ is its expected discounted return over $n$ steps from $s$ for a real discount
$\gamma$. Then for every $n$, every state $c$ and every real $\gamma$,
$V^\gamma_a(n, c) = \sum_{t < n} (\gamma / k)^t$ if $a_n = c$ and $V^\gamma_a(n, c) = 0$ otherwise;
for $n = 0$ both are $0$.

Source: derived here. -/
theorem finiteHorizonPolicyValue_matchingMDP (A : Type*) [Fintype A] [DecidableEq A] (γ : ℝ)
    (a : ℕ → A) (n : ℕ) (c : A) :
    finiteHorizonPolicyValue (matchingMDP A) γ (fun j _ => a j) n (some c) =
      if a n = c then ∑ t ∈ range n, (γ / Fintype.card A) ^ t else 0 :=
  (finiteHorizonPolicyValue_matchingMDP_aux γ a n).2 c

/-- **In the matching process with a discount $\gamma \ge 0$ and $k$ actions, both bounds are
attained: the best plan, a sequence of actions chosen in advance from a given start state without
seeing the later states, is worth the optimal value for the discount $\gamma / k$, and the optimal
value exceeds it by $\sum_{t < n} \gamma^t (1 - k^{-t})$.** For a finite nonempty set $A$ of $k$
actions, the matching process has the states $c \in A$ and one more state $\star$; in the state
$c$ the action $c$ pays $1$ and leads to each state $c' \in A$ with probability $1/k$, any other
action pays $0$ and leads to $\star$, which pays $0$ and stays. A plan is a sequence
$a = (a_j)_{j \ge 1}$ of actions, $a_j$ taken with $j$ steps left in every state, with the return
$V^\gamma_a(n, s)$ over $n$ steps from $s$; $V^*_\beta(n, s)$ is the optimal value over $n$ steps
for the discount $\beta$, by backward recursion from the value $0$. Then for every $n$ and every
state $c$:

1. the largest value $V^\gamma_a(n, c)$ over all plans $a$ exists and equals $V^*_{\gamma/k}(n, c)$;
2. $V^*_\gamma(n, c) = V^*_{\gamma/k}(n, c) + \sum_{t < n} \gamma^t (1 - k^{-t})$.

Source: derived here. -/
theorem isGreatest_plan_matchingMDP (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (c : A) :
    IsGreatest (Set.range fun a : ℕ → A =>
        finiteHorizonPolicyValue (matchingMDP A) γ (fun j _ => a j) n (some c))
      (finiteHorizonValue (matchingMDP A) (γ / Fintype.card A) n (some c)) ∧
    finiteHorizonValue (matchingMDP A) γ n (some c) =
      finiteHorizonValue (matchingMDP A) (γ / Fintype.card A) n (some c) +
        ∑ t ∈ range n, γ ^ t * (1 - ((Fintype.card A : ℝ)⁻¹) ^ t) := by
  have hβ : 0 ≤ γ / Fintype.card A := div_nonneg hγ (by positivity)
  rw [finiteHorizonValue_matchingMDP A hβ, finiteHorizonValue_matchingMDP A hγ]
  refine ⟨⟨⟨fun _ => c, ?_⟩, ?_⟩, ?_⟩
  · simp only [finiteHorizonPolicyValue_matchingMDP, ite_true]
  · rintro v ⟨a, rfl⟩
    simp only [finiteHorizonPolicyValue_matchingMDP]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun t _ => pow_nonneg hβ t
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [div_eq_mul_inv, mul_pow]
    ring

end Cslib.Algorithms.Lean.MarkovDecision.PlansFixedInAdvance
