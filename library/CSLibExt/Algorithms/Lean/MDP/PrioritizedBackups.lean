/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Value iteration that always backs up the state with the largest residual

Instead of applying the Bellman optimality operator `T` to all the states at once, one can back
up one state at a time: `V_{k+1}` is `V_k` with the value at the state `s_k` replaced by
`(T V_k)(s_k)` (`backups`). Prioritized backups choose for `s_k` a state with the largest
residual `(T V_k)(s) - V_k(s)` (`IsLargestResidual`). All the statements are for a Markov decision
process with finitely many states, a nonempty finite set of actions, real rewards and stochastic
transition probabilities, a discount `0 ≤ γ < 1`, and the optimal value `V*`, the fixed point of
`T`.

* `backups_mono`: subtracting `m / (1 - γ)` from `V` when `V - TV ≤ m` gives `W ≤ TW` for the
  shifted function `W`. From `V₀ ≤ T V₀`, for any choice of states the values are nondecreasing and
  bounded above by their Bellman update and by `V*`.
* `optimalValue_sub_le`: if `TV - V ≤ r` then `V* - V ≤ r / (1 - γ)`; so with prioritized backups
  the residual of the chosen state bounds `(1 - γ) (V* - V_k)`, a stopping test.
* `sum_optimalValue_sub_backups_le`: with prioritized backups, from any start,
  `∑_s (V*(s) - V_k(s)) ≤ (1 - (1 - γ)/n)^k ∑_s (V*(s) - V_0(s))` with `n` the number of states,
  and `(1 - (1 - γ)/n)^n ≤ e^{-(1 - γ)}`. If `V₀ ≤ V*` then `V_k ≤ V*` for every `k`, so these sums
  are the total errors.

This is a guarantee per single backup, together with a stopping test. It does not compare running
times or include the cost of finding the largest residual.

The proofs use only that `T` is monotone and that `T(V + c) = TV + γ c` for constants `c`. For
nonempty states let `e = max_s (V* - V)(s)`. If `TV - V ≤ r`, then `V* = T V* ≤ TV + γ e`, so `e ≤
r + γ e`. For prioritized backups the new signed sum is the old sum minus the largest residual
`r_k`, with `r_k ≥ (1 - γ) max_s (V* - V_k)(s) ≥ ((1 - γ)/n) ∑_s (V* - V_k)(s)`.

## References

* A. W. Moore and C. G. Atkeson, *Prioritized Sweeping: Reinforcement Learning with Less Data and
  Less Time*, Machine Learning 13, 1993 (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.PrioritizedBackups

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-! ### Backups one state at a time -/

/-- **Values after backing up one state at a time.** Let $M$ be a Markov decision process with a
finite set $S$ of states, a nonempty finite set of actions, real rewards $r(s, a)$ and real
transition weights $p(s, a, s')$, let $\gamma$ be a real number and $(TV)(s) = \max_a \bigl(r(s,
a) + \gamma \sum_{s'} p(s, a, s') V(s')\bigr)$. For a start $V_0 : S \to \mathbb R$ and states $s_0,
s_1, \dots$, let $V_{k+1}$ be $V_k$ with the value at $s_k$ replaced by $(T V_k)(s_k)$.

Source: introduced here as notation. -/
noncomputable def backups (M : MDP S A ℝ) (γ : ℝ) (V₀ : S → ℝ) (σ : ℕ → S) : ℕ → S → ℝ
  | 0 => V₀
  | k + 1 =>
    Function.update (backups M γ V₀ σ k) (σ k) (bellman M γ (backups M γ V₀ σ k) (σ k))

/-- **Every backed-up state has the largest residual.** Let $M$ be a Markov decision process with a
finite set $S$ of states, a nonempty finite set of actions, real rewards $r(s, a)$ and real
transition weights $p(s, a, s')$, let $\gamma$ be a real number and $(TV)(s) = \max_a \bigl(r(s,
a) + \gamma \sum_{s'} p(s, a, s') V(s')\bigr)$. For a start $V_0 : S \to \mathbb R$ and states $s_0,
s_1, \dots$, let $V_{k+1}$ be $V_k$ with the value at $s_k$ replaced by $(T V_k)(s_k)$. The property
is that $(T V_k)(s) - V_k(s) \le (T V_k)(s_k) - V_k(s_k)$ for every $k$ and every state $s$.

Source: introduced here as notation. -/
def IsLargestResidual (M : MDP S A ℝ) (γ : ℝ) (V₀ : S → ℝ) (σ : ℕ → S) : Prop :=
  ∀ k s, bellman M γ (backups M γ V₀ σ k) s - backups M γ V₀ σ k s ≤
    bellman M γ (backups M γ V₀ σ k) (σ k) - backups M γ V₀ σ k (σ k)

/-! ### Monotone operators that commute with constant shifts -/

omit [Fintype S] [DecidableEq S] in
-- If `T` is monotone with `T(V + c) = TV + γc` and fixes `V*`, then `TV - V ≤ r` gives
-- `V* - V ≤ r / (1 - γ)`.
private theorem fixed_sub_le [Finite S] {T : (S → ℝ) → S → ℝ} {γ : ℝ} (hγ1 : γ < 1)
    (hmono : Monotone T)
    (hshift : ∀ V c, T (fun s ↦ V s + c) = fun s ↦ T V s + γ * c) {Vs : S → ℝ}
    (hfix : T Vs = Vs) {V : S → ℝ} {r : ℝ} (hr : ∀ s, T V s - V s ≤ r) :
    ∀ s, Vs s - V s ≤ r / (1 - γ) := by
  have := Fintype.ofFinite S
  intro s
  set e := univ.sup' ⟨s, mem_univ s⟩ fun t ↦ Vs t - V t
  have hle : ∀ t, Vs t - V t ≤ e := fun t ↦ le_sup' (fun t ↦ Vs t - V t) (mem_univ t)
  -- `V* ≤ V + e`, so `V* = T V* ≤ T V + γ e`.
  have hT : ∀ t, Vs t ≤ T V t + γ * e := by
    intro t
    have h1 : Vs ≤ fun t ↦ V t + e := fun t ↦ by linarith [hle t]
    have h2 := hmono h1 t
    rw [hfix, hshift] at h2
    exact h2
  have he : e ≤ r + γ * e := sup'_le _ _ fun t _ ↦ by linarith [hT t, hr t]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [hle s]

omit [Fintype S] [DecidableEq S] in
-- If `T` is monotone with `T(V + c) = TV + γc` and fixes `V*`, then `V - TV ≤ r` gives
-- `V - V* ≤ r / (1 - γ)`.
private theorem excess_le [Finite S] {T : (S → ℝ) → S → ℝ} {γ : ℝ} (hγ1 : γ < 1)
    (hmono : Monotone T)
    (hshift : ∀ V c, T (fun s ↦ V s + c) = fun s ↦ T V s + γ * c) {Vs : S → ℝ}
    (hfix : T Vs = Vs) {V : S → ℝ} {r : ℝ} (hr : ∀ s, V s - T V s ≤ r) :
    ∀ s, V s - Vs s ≤ r / (1 - γ) := by
  have := Fintype.ofFinite S
  intro s
  set e := univ.sup' ⟨s, mem_univ s⟩ fun t ↦ V t - Vs t
  have hle : ∀ t, V t - Vs t ≤ e := fun t ↦ le_sup' (fun t ↦ V t - Vs t) (mem_univ t)
  have hT : ∀ t, T V t ≤ Vs t + γ * e := by
    intro t
    have h1 : V ≤ fun t ↦ Vs t + e := fun t ↦ by linarith [hle t]
    have h2 := hmono h1 t
    rw [hshift, hfix] at h2
    exact h2
  have he : e ≤ r + γ * e := sup'_le _ _ fun t _ ↦ by linarith [hT t, hr t]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [hle s]

/-! ### The Bellman optimality operator -/

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- Adding a constant `c` to `V` adds `γ c` to every action value.
private theorem qValue_add_const {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (V : S → ℝ)
    (c : ℝ) (s : S) (a : A) :
    qValue M γ (fun s' ↦ V s' + c) s a = qValue M γ V s a + γ * c := by
  simp only [qValue, mul_add, sum_add_distrib, ← sum_mul, hM.2 s a, one_mul]
  ring

omit [DecidableEq S] in
-- Adding a constant `c` to `V` adds `γ c` to `T V`.
private theorem bellman_add_const {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (V : S → ℝ)
    (c : ℝ) : bellman M γ (fun s ↦ V s + c) = fun s ↦ bellman M γ V s + γ * c := by
  funext s
  have e : qValue M γ (fun s' ↦ V s' + c) s = fun a ↦ qValue M γ V s a + γ * c :=
    funext (qValue_add_const hM V c s)
  simp only [bellman, e]
  apply le_antisymm
  · exact sup'_le _ _ fun a _ ↦ by
      have := le_sup' (qValue M γ V s) (mem_univ a)
      linarith
  · have h : univ.sup' univ_nonempty (qValue M γ V s) ≤
        univ.sup' univ_nonempty (fun a ↦ qValue M γ V s a + γ * c) - γ * c :=
      sup'_le _ _ fun a _ ↦ by
        have := le_sup' (fun a ↦ qValue M γ V s a + γ * c) (mem_univ a)
        linarith
    linarith

omit [DecidableEq S] in
-- The Bellman optimality operator is monotone.
private theorem bellman_monotone {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) :
    Monotone (bellman M γ) := fun _ _ h ↦ bellman_mono hM hγ0 h

-- One backup at `s` from a function below its Bellman update raises it and keeps it below its
-- Bellman update.
private theorem update_le {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    {V : S → ℝ} (hV : V ≤ bellman M γ V) (s : S) :
    V ≤ Function.update V s (bellman M γ V s) ∧
      Function.update V s (bellman M γ V s) ≤
        bellman M γ (Function.update V s (bellman M γ V s)) := by
  have h1 : V ≤ Function.update V s (bellman M γ V s) := by
    intro t
    rw [Function.update_apply]
    split_ifs with h
    · rw [h]; exact hV s
    · exact le_rfl
  refine ⟨h1, fun t ↦ ?_⟩
  have h2 := bellman_mono hM hγ0 h1 t
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]; rw [h] at h2; exact h2
  · exact (hV t).trans h2

-- The sum `∑_s (V*(s) - V_k(s))` decreases at each backup by the residual of the backed-up state.
private theorem sum_backups_succ (M : MDP S A ℝ) (γ : ℝ) (V₀ : S → ℝ) (σ : ℕ → S) (W : S → ℝ)
    (k : ℕ) : ∑ s, (W s - backups M γ V₀ σ (k + 1) s) = ∑ s, (W s - backups M γ V₀ σ k s) -
      (bellman M γ (backups M γ V₀ σ k) (σ k) - backups M γ V₀ σ k (σ k)) := by
  have e : ∀ s, W s - backups M γ V₀ σ (k + 1) s = (W s - backups M γ V₀ σ k s) -
      if s = σ k then bellman M γ (backups M γ V₀ σ k) (σ k) - backups M γ V₀ σ k (σ k)
      else 0 := by
    intro s
    simp only [backups, Function.update_apply]
    split_ifs with h
    · rw [h]; ring
    · ring
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

-- Values below the fixed point stay below it, for any choice of the backed-up states.
private theorem backups_le_of_le {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    {Vs : S → ℝ} (hfix : bellman M γ Vs = Vs) {V₀ : S → ℝ} (h : V₀ ≤ Vs) (σ : ℕ → S) (k : ℕ) :
    backups M γ V₀ σ k ≤ Vs := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro t
    simp only [backups, Function.update_apply]
    split_ifs with ht
    · have h2 := bellman_mono hM hγ0 ih (σ k)
      rw [hfix] at h2
      rw [ht]
      exact h2
    · exact ih t

/-! ### The theorems -/

/-- **In a finite stochastic decision process with nonempty actions and discount $0\le\gamma<1$,
single-state backups from values at or below their Bellman update are nondecreasing and bounded
above by the optimal value.** Let $M$ be a Markov decision process with finitely many states, a
nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities $p(s, a, s') \ge
0$ with $\sum_{s'} p(s, a, s') = 1$, let $0 \le \gamma < 1$, let $(TV)(s) = \max_a \bigl(r(s, a) +
\gamma \sum_{s'} p(s, a, s') V(s')\bigr)$ be the Bellman optimality operator and $V^*$ its fixed
point. For a start $V_0$ and states $s_0, s_1, \dots$, let $V_{k+1}$ be $V_k$ with the value at
$s_k$ replaced by $(T V_k)(s_k)$.

1. For every $V$ and every real $m$ with $V(s) - (TV)(s) \le m$ for every state $s$, the function
   $W = V - m/(1 - \gamma)$ satisfies $W \le TW$.
2. If $V_0 \le T V_0$, then for any states $s_0, s_1, \dots$ and every $k$: $V_k \le V_{k+1}$,
   $V_k \le T V_k$ and $V_k \le V^*$.

Source: the constant shift and monotone single-state iteration use the order and shift properties of
discounted dynamic programming; see M. L. Puterman, *Markov Decision Processes*, Section 6.3 (not
read; unverified), for value iteration and residual bounds. Here the order statement allows any
sequence of states. -/
theorem backups_mono {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ (V : S → ℝ) (m : ℝ), (∀ s, V s - bellman M γ V s ≤ m) →
      (fun s ↦ V s - m / (1 - γ)) ≤ bellman M γ (fun s ↦ V s - m / (1 - γ))) ∧
    ∀ (V₀ : S → ℝ) (σ : ℕ → S), V₀ ≤ bellman M γ V₀ → ∀ k,
      backups M γ V₀ σ k ≤ backups M γ V₀ σ (k + 1) ∧
      backups M γ V₀ σ k ≤ bellman M γ (backups M γ V₀ σ k) ∧
      backups M γ V₀ σ k ≤ optimalValue M γ hM hγ0 hγ1 := by
  refine ⟨fun V m hm s ↦ ?_, fun V₀ σ h₀ k ↦ ?_⟩
  · -- `T(V - c) = TV - γ c ≥ V - m - γ c = V - c` with `c = m / (1 - γ)`.
    have e := bellman_add_const (γ := γ) hM V (-(m / (1 - γ)))
    simp only [← sub_eq_add_neg] at e
    rw [e]
    have h1 : m = m / (1 - γ) - γ * (m / (1 - γ)) := by field_simp
    linarith [hm s]
  · -- Below the Bellman update at every step, hence below the fixed point.
    have hbelow : ∀ k, backups M γ V₀ σ k ≤ bellman M γ (backups M γ V₀ σ k) := by
      intro k
      induction k with
      | zero => exact h₀
      | succ k ih => exact (update_le hM hγ0 ih (σ k)).2
    refine ⟨(update_le hM hγ0 (hbelow k) (σ k)).1, hbelow k, fun s ↦ ?_⟩
    have := excess_le hγ1 (bellman_monotone hM hγ0) (bellman_add_const hM)
      (bellman_optimalValue hM hγ0 hγ1) (V := backups M γ V₀ σ k) (r := 0)
      (fun s ↦ by linarith [hbelow k s]) s
    rw [zero_div] at this
    linarith

/-- **In a finite stochastic decision process with nonempty actions and discount $0\le\gamma<1$, an
upper bound on the signed Bellman residual gives a one-sided bound on the optimal value minus the
current value.** Let $M$ be a Markov decision process with finitely many states, a nonempty finite
set of actions, real rewards $r(s, a)$ and transition probabilities $p(s, a, s') \ge 0$ with
$\sum_{s'} p(s, a, s') = 1$, let $0 \le \gamma < 1$, let $(TV)(s) = \max_a \bigl(r(s, a) + \gamma
\sum_{s'} p(s, a, s') V(s')\bigr)$ be the Bellman optimality operator and $V^*$ its fixed point.

1. For every $V$ and every real $r$ with $(TV)(s) - V(s) \le r$ for every state $s$:
   $V^*(s) - V(s) \le r/(1 - \gamma)$ for every state $s$.
2. For a start $V_0$ and states $s_0, s_1, \dots$, let $V_{k+1}$ be $V_k$ with the value at $s_k$
   replaced by $(T V_k)(s_k)$. Assume that each $s_k$ has the largest residual:
   $(T V_k)(s) - V_k(s) \le (T V_k)(s_k) - V_k(s_k)$ for every state $s$. Then for every $k$ and
   every state $s$: $V^*(s) - V_k(s) \le \bigl((T V_k)(s_k) - V_k(s_k)\bigr)/(1 - \gamma)$.

Source: item 1 is the one-sided form of the discounted value-iteration residual bounds in M. L.
Puterman, *Markov Decision Processes*, Section 6.3 (not read; unverified). Item 2 applies that bound
to the largest signed residual along the single-state updates. -/
theorem optimalValue_sub_le {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    (∀ (V : S → ℝ) (r : ℝ), (∀ s, bellman M γ V s - V s ≤ r) →
      ∀ s, optimalValue M γ hM hγ0 hγ1 s - V s ≤ r / (1 - γ)) ∧
    ∀ (V₀ : S → ℝ) (σ : ℕ → S), IsLargestResidual M γ V₀ σ → ∀ k s,
      optimalValue M γ hM hγ0 hγ1 s - backups M γ V₀ σ k s ≤
        (bellman M γ (backups M γ V₀ σ k) (σ k) - backups M γ V₀ σ k (σ k)) / (1 - γ) := by
  have key : ∀ (V : S → ℝ) (r : ℝ), (∀ s, bellman M γ V s - V s ≤ r) →
      ∀ s, optimalValue M γ hM hγ0 hγ1 s - V s ≤ r / (1 - γ) := fun V r hr ↦
    fixed_sub_le hγ1 (bellman_monotone hM hγ0) (bellman_add_const hM)
      (bellman_optimalValue hM hγ0 hγ1) hr
  exact ⟨key, fun V₀ σ hσ k ↦ key _ _ (hσ k)⟩

/-- **In a finite stochastic decision process with $n\ge1$ states, nonempty actions and discount
$0\le\gamma<1$, from values at or below the optimum each largest-residual backup leaves at most
$1-(1-\gamma)/n$ times the previous total error.** Let $M$ be a Markov decision process with
finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $p(s, a, s') \ge 0$ with $\sum_{s'} p(s, a, s') = 1$, let $0 \le \gamma < 1$, let
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} p(s, a, s') V(s')\bigr)$ be the Bellman
optimality operator and $V^*$ its fixed point. For a start $V_0$ and states $s_0, s_1, \dots$, let
$V_{k+1}$ be $V_k$ with the value at $s_k$ replaced by $(T V_k)(s_k)$. Assume that each $s_k$ has
the largest residual: $(T V_k)(s) - V_k(s) \le (T V_k)(s_k) - V_k(s_k)$ for every state $s$. Since a
state is backed up, the set of states is not empty; let $n \ge 1$ be its number of elements and $q =
1 - (1 - \gamma)/n$.

1. For every $k$: $\sum_s \bigl(V^*(s) - V_k(s)\bigr) \le q^k \sum_s \bigl(V^*(s) - V_0(s)\bigr)$.
2. $q^n \le e^{-(1 - \gamma)}$.
3. If $V_0 \le V^*$, then $V_k \le V^*$ for every $k$: every term of the sums in item 1 is
   nonnegative, and they are the total errors of $V_k$ and $V_0$.

Source: A. W. Moore and C. G. Atkeson, *Prioritized Sweeping: Reinforcement Learning with Less Data
and Less Time*, Machine Learning 13, 1993 (not read; unverified), prioritize predecessor updates
using value changes. Derived here: the rate for choosing a global maximum of the signed residual at
each step. -/
theorem sum_optimalValue_sub_backups_le {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V₀ : S → ℝ} {σ : ℕ → S} (hσ : IsLargestResidual M γ V₀ σ) :
    (∀ k, ∑ s, (optimalValue M γ hM hγ0 hγ1 s - backups M γ V₀ σ k s) ≤
      (1 - (1 - γ) / Fintype.card S) ^ k * ∑ s, (optimalValue M γ hM hγ0 hγ1 s - V₀ s)) ∧
    (1 - (1 - γ) / Fintype.card S) ^ Fintype.card S ≤ Real.exp (-(1 - γ)) ∧
    (V₀ ≤ optimalValue M γ hM hγ0 hγ1 → ∀ k,
      backups M γ V₀ σ k ≤ optimalValue M γ hM hγ0 hγ1) := by
  set n := Fintype.card S
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨σ 0⟩)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := Fintype.card_pos_iff.2 ⟨σ 0⟩
    exact_mod_cast this
  set q := 1 - (1 - γ) / n
  have hq0 : 0 ≤ q := by
    have : (1 - γ) / n ≤ 1 := by rw [div_le_one hn]; linarith
    simp only [q]; linarith
  refine ⟨fun k ↦ ?_, ?_, fun h ↦
    backups_le_of_le hM hγ0 (bellman_optimalValue hM hγ0 hγ1) h σ⟩
  · induction k with
    | zero => simp [backups]
    | succ k ih =>
      set Vk := backups M γ V₀ σ k
      set r := bellman M γ Vk (σ k) - Vk (σ k)
      -- The sum is at most `n r / (1 - γ)`.
      have hbound := (optimalValue_sub_le hM hγ0 hγ1).2 V₀ σ hσ k
      have hsum : ∑ s, (optimalValue M γ hM hγ0 hγ1 s - Vk s) ≤ n * (r / (1 - γ)) := by
        calc _ ≤ ∑ _s : S, r / (1 - γ) := sum_le_sum fun s _ ↦ hbound s
          _ = n * (r / (1 - γ)) := by rw [sum_const, card_univ, nsmul_eq_mul]
      have hstep : ∑ s, (optimalValue M γ hM hγ0 hγ1 s - backups M γ V₀ σ (k + 1) s) ≤
          q * ∑ s, (optimalValue M γ hM hγ0 hγ1 s - Vk s) := by
        rw [sum_backups_succ]
        have h1γ : 0 < 1 - γ := by linarith
        have : (1 - γ) / n * ∑ s, (optimalValue M γ hM hγ0 hγ1 s - Vk s) ≤ r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hn]
          have := mul_le_mul_of_nonneg_left hsum h1γ.le
          have e : (1 - γ) * (n * (r / (1 - γ))) = r * n := by field_simp
          linarith
        simp only [q, sub_mul, one_mul]
        linarith
      calc _ ≤ q * ∑ s, (optimalValue M γ hM hγ0 hγ1 s - Vk s) := hstep
        _ ≤ q * (q ^ k * ∑ s, (optimalValue M γ hM hγ0 hγ1 s - V₀ s)) :=
          mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by ring
  · -- `(1 + x)^n ≤ e^{n x}` with `x = -(1 - γ) / n`.
    have h := Real.add_one_le_exp (-(1 - γ) / n)
    have hq : q ≤ Real.exp (-(1 - γ) / n) := by
      have e : q = -(1 - γ) / n + 1 := by simp only [q]; ring
      rw [e]; exact h
    calc q ^ n ≤ Real.exp (-(1 - γ) / n) ^ n := pow_le_pow_left₀ hq0 hq n
      _ = Real.exp (-(1 - γ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

end Cslib.Algorithms.Lean.MarkovDecision.PrioritizedBackups
