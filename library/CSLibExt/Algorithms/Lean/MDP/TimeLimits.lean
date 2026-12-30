/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Pi
import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time limits taken for ends

Training episodes are often cut after a fixed number $T$ of steps although the task goes on. If the
cut is taken for the end of the task, the last step of each episode is updated toward its reward
alone, without the value of the next state. Which values does temporal-difference learning then
find, and can they change a choice? Here the process is a finite Markov reward process with a
stochastic matrix $P$, a reward $r$ and a discount $\gamma$; episodes of $T$ steps start from
weights $\nu$, and what is studied is the mean over the episodes of the updates at each state, and
the values at which these mean updates vanish.

* The mean update at a state $s$ is the mean number $d(s)$ of visits to $s$ times the
  temporal-difference error for the discount $\gamma$ when the value after the cut is used, and for
  the discount $\gamma (1 - \kappa(s))$ when the cut is taken for an end, where $\kappa(s)$ is the
  fraction of the visits to $s$ that are last steps. For $0 \le \gamma < 1$ and states that are all
  visited, the values left unchanged are, respectively, the true values and the values of this
  discount that depends on the state.
* From a stationary start, $\kappa(s) = 1/T$: a time limit of $T$ steps taken for an end replaces
  $\gamma$ by $\gamma (1 - 1/T)$.
* This can reverse a choice: with two states that alternate, $T = 10$ and $\gamma = 9/10$, a reward
  $1$ now has a larger value than a reward $6/5$ one step later when the cut is taken for an end,
  and a smaller one with the true values.

A reading: with $T = 1000$ and $\gamma = 0.999$, the effective horizon $1/(1 - \gamma) = 1000$
becomes $1/(1 - \gamma (1 - 1/T)) = 1000000/1999$, about $500$. In this model the values of the task
are found by using the value of the next state at a time limit. Not claimed: anything when the time
is part of the state, where the limit is a real end; function approximation; sampled updates and
their convergence, since only the mean updates are studied.

## Results

* `meanUpdate_eq`: the mean updates and the values they leave unchanged.
* `stationary_start`: a stationary start and the discount $\gamma (1 - 1/T)$.
* `best_choice_changes`: a choice reversed by the cut.

## Implementation notes

States form a finite type with decidable equality, and matrices are in `rowStochastic`; the law of
the state at time $t$ is `ν ᵥ* P ^ t`. An episode is a function `Fin (T + 1) → S`, with weight
`episodeWeight`; `episodeUpdate` sums the updates of an episode at a state, the flag `bootstrap`
saying whether the last step uses the value after the cut, and `meanUpdate` averages them. The mean
number of visits is `visits`, the mean number of last steps `lastState`, and their quotient
`endRate`. The true values are given by `Simplex.mrpValue`. The values of the discount that depends
on the state are given by `sspValue` for a stochastic shortest path problem with one action, whose
transitions are $\gamma (1 - \kappa(s)) P(s, s')$.

## References

* F. Pardo, A. Tavakoli, V. Levdik and P. Kormushev, *Time Limits in Reinforcement Learning*, ICML
  2018 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TimeLimits

open Finset Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

-- The weight of an episode `x` of `T` steps: the start weight of its first state times the
-- probabilities of its steps.
@[nolint docBlame]
def episodeWeight (ν : S → ℝ) (P : Matrix S S ℝ) {T : ℕ} (x : Fin (T + 1) → S) : ℝ :=
  ν (x 0) * ∏ t : Fin T, P (x t.castSucc) (x t.succ)

-- The sum of the temporal-difference updates at `s` along an episode `x` of `T` steps. A step
-- from `s` to `s'` has the target `r s + γ * V s'`, except the last step when `bootstrap` is
-- false: its target is then `r s`.
@[nolint docBlame]
def episodeUpdate (r : S → ℝ) (γ : ℝ) (bootstrap : Bool) (V : S → ℝ) (s : S) {T : ℕ}
    (x : Fin (T + 1) → S) : ℝ :=
  ∑ t : Fin T, if x t.castSucc = s then
    r s + (if bootstrap = true ∨ t.val + 1 < T then γ * V (x t.succ) else 0) - V s else 0

-- The mean over the episodes of `T` steps of the updates at `s`.
@[nolint docBlame]
def meanUpdate (ν : S → ℝ) (P : Matrix S S ℝ) (T : ℕ) (r : S → ℝ) (γ : ℝ) (bootstrap : Bool)
    (V : S → ℝ) (s : S) : ℝ :=
  ∑ x : Fin (T + 1) → S, episodeWeight ν P x * episodeUpdate r γ bootstrap V s x

-- The mean number of visits of `s` in an episode of `T` steps.
@[nolint docBlame]
def visits (ν : S → ℝ) (P : Matrix S S ℝ) (T : ℕ) (s : S) : ℝ :=
  ∑ t ∈ range T, (ν ᵥ* P ^ t) s

-- The probability that the last step of an episode of `T` steps starts from `s`.
@[nolint docBlame]
def lastState (ν : S → ℝ) (P : Matrix S S ℝ) (T : ℕ) (s : S) : ℝ :=
  (ν ᵥ* P ^ (T - 1)) s

-- The share of the visits of `s` that are the last step of the episode (`0` if there is none).
@[nolint docBlame]
noncomputable def endRate (ν : S → ℝ) (P : Matrix S S ℝ) (T : ℕ) (s : S) : ℝ :=
  lastState ν P T s / visits ν P T s

/-! ### Laws of the states and steps of an episode -/

omit [DecidableEq S] in
-- A sum over the episodes of `T + 1` steps as a sum over the episodes of `T` steps and the last
-- state.
private theorem sum_snoc {T : ℕ} (F : (Fin (T + 2) → S) → ℝ) :
    ∑ x : Fin (T + 2) → S, F x = ∑ y : Fin (T + 1) → S, ∑ b : S, F (Fin.snoc y b) := by
  rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [Fintype S] [DecidableEq S] in
-- The weight of an episode with one more step.
private theorem episodeWeight_snoc (ν : S → ℝ) (P : Matrix S S ℝ) {T : ℕ}
    (y : Fin (T + 1) → S) (b : S) :
    episodeWeight ν P (Fin.snoc y b : Fin (T + 2) → S) =
      episodeWeight ν P y * P (y (Fin.last T)) b := by
  simp only [episodeWeight, Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc y b : Fin (T + 2) → S) 0 = y 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [h0, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
  ring

-- The law of the state of an episode at time `i` is `ν P^i`.
private theorem sum_episodeWeight_state {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (ν : S → ℝ) {T : ℕ} (i : Fin (T + 1)) (g : S → ℝ) :
    ∑ x : Fin (T + 1) → S, episodeWeight ν P x * g (x i) =
      ∑ a, (ν ᵥ* P ^ (i : ℕ)) a * g a := by
  induction T generalizing g with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [episodeWeight]
  | succ T ih =>
    rw [sum_snoc]
    induction i using Fin.lastCases with
    | last =>
      simp only [episodeWeight_snoc, Fin.snoc_last, mul_assoc, ← mul_sum]
      rw [ih (Fin.last T) fun a => ∑ b, P a b * g b, Fin.val_last, Fin.val_last, pow_succ,
        ← vecMul_vecMul]
      generalize ν ᵥ* P ^ T = u
      simp only [vecMul, dotProduct, mul_sum, sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    | cast j =>
      simp only [episodeWeight_snoc, Fin.snoc_castSucc, Fin.val_castSucc]
      rw [← ih j g]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, ← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]

-- The law of the step of an episode at time `t`: from `a` with probability `(ν P^t)(a)`, then to
-- `b` with probability `P a b`.
private theorem sum_episodeWeight_step {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (ν : S → ℝ) {T : ℕ} (t : Fin T) (f : S → S → ℝ) :
    ∑ x : Fin (T + 1) → S, episodeWeight ν P x * f (x t.castSucc) (x t.succ) =
      ∑ a, (ν ᵥ* P ^ (t : ℕ)) a * ∑ b, P a b * f a b := by
  induction T generalizing f with
  | zero => exact t.elim0
  | succ T ih =>
    rw [sum_snoc]
    induction t using Fin.lastCases with
    | last =>
      simp only [episodeWeight_snoc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
        mul_assoc, ← mul_sum]
      exact sum_episodeWeight_state hP ν (Fin.last T) fun a => ∑ b, P a b * f a b
    | cast j =>
      simp only [episodeWeight_snoc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc]
      rw [← ih j f]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, ← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]

/-! ### The mean update -/

-- The mean update as a sum over the times of the episode.
private theorem meanUpdate_eq_sum {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) (ν : S → ℝ)
    (T : ℕ) (r : S → ℝ) (γ : ℝ) (bootstrap : Bool) (V : S → ℝ) (s : S) :
    meanUpdate ν P T r γ bootstrap V s = ∑ t ∈ range T, (ν ᵥ* P ^ t) s *
      (r s - V s + if bootstrap = true ∨ t + 1 < T then γ * ∑ s', P s s' * V s' else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => (ν ᵥ* P ^ t) s *
      (r s - V s + if bootstrap = true ∨ t + 1 < T then γ * ∑ s', P s s' * V s' else 0)) T]
  simp only [meanUpdate, episodeUpdate, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have h := sum_episodeWeight_step hP ν t fun a c =>
    if a = s then r s + (if bootstrap = true ∨ t.val + 1 < T then γ * V c else 0) - V s else 0
  rw [h, sum_eq_single s (fun a _ ha => by simp [ha]) (by simp)]
  simp only [↓reduceIte]
  congr 1
  have hrow := sum_row_of_mem_rowStochastic hP s
  split_ifs
  · have h1 : ∑ c, P s c * (r s + γ * V c - V s) =
        (∑ c, P s c) * (r s - V s) + ∑ c, γ * (P s c * V c) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [h1, hrow, one_mul]
  · have h1 : ∑ c, P s c * (r s + 0 - V s) = (∑ c, P s c) * (r s - V s) := by
      rw [sum_mul]
      exact sum_congr rfl fun c _ => by ring
    rw [h1, hrow, one_mul, add_zero]

-- The probability of a state at a time is nonnegative.
private theorem vecMul_pow_nonneg {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {ν : S → ℝ}
    (hν : ∀ s, 0 ≤ ν s) (t : ℕ) (s : S) : 0 ≤ (ν ᵥ* P ^ t) s :=
  nonneg_vecMul_of_mem_rowStochastic (pow_mem hP t) hν s

-- The mean number of visits of `s` that are not last steps is `d(s) (1 - κ(s))`.
private theorem sum_notLast {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {ν : S → ℝ}
    (hν : ∀ s, 0 ≤ ν s) (T : ℕ) (s : S) :
    ∑ t ∈ range T, (if t + 1 < T then (ν ᵥ* P ^ t) s else 0) =
      visits ν P T s * (1 - endRate ν P T s) := by
  rcases T with _ | n
  · simp [visits]
  · have hsplit : ∑ t ∈ range (n + 1), (if t + 1 < n + 1 then (ν ᵥ* P ^ t) s else 0) =
        ∑ t ∈ range n, (ν ᵥ* P ^ t) s := by
      rw [sum_range_succ, ite_eq_right_iff.2 fun h => absurd h (lt_irrefl _), add_zero]
      exact sum_congr rfl fun t ht => ite_eq_left_iff.2 fun h =>
        absurd (by simpa using mem_range.1 ht) h
    have hd : visits ν P (n + 1) s = ∑ t ∈ range n, (ν ᵥ* P ^ t) s + lastState ν P (n + 1) s := by
      rw [visits, sum_range_succ, lastState, Nat.add_sub_cancel]
    rw [hsplit, endRate]
    have hl : 0 ≤ lastState ν P (n + 1) s := vecMul_pow_nonneg hP hν _ s
    have hr : 0 ≤ ∑ t ∈ range n, (ν ᵥ* P ^ t) s :=
      sum_nonneg fun t _ => vecMul_pow_nonneg hP hν t s
    rcases eq_or_ne (visits ν P (n + 1) s) 0 with h0 | h0
    · rw [h0, zero_mul]
      linarith
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ h0]
      linarith

-- The fraction of the visits that are last steps lies in `[0, 1]`.
private theorem endRate_mem {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {ν : S → ℝ}
    (hν : ∀ s, 0 ≤ ν s) (T : ℕ) (s : S) :
    0 ≤ endRate ν P T s ∧ endRate ν P T s ≤ 1 := by
  have hl : 0 ≤ lastState ν P T s := vecMul_pow_nonneg hP hν _ s
  have hd : 0 ≤ visits ν P T s := sum_nonneg fun t _ => vecMul_pow_nonneg hP hν t s
  refine ⟨div_nonneg hl hd, ?_⟩
  rcases hd.eq_or_lt with h0 | h0
  · rw [endRate, ← h0, div_zero]
    exact zero_le_one
  · refine div_le_one_of_le₀ ?_ hd
    rcases T with _ | n
    · simp [visits] at h0
    · rw [visits, sum_range_succ, lastState, Nat.add_sub_cancel]
      linarith [sum_nonneg fun t (_ : t ∈ range n) => vecMul_pow_nonneg hP hν t s]

/-! ### A discount that depends on the state -/

-- The process with the discount `γ (1 - κ s)` at `s`, as a stochastic shortest path problem with
-- one action: after a step from `s` it goes on with probability `γ (1 - κ s)`.
private def discountMDP (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (κ : S → ℝ) : MDP S Unit ℝ where
  reward s _ := r s
  prob s _ s' := γ * (1 - κ s) * P s s'

omit [DecidableEq S] in
-- Its Bellman operator.
private theorem policyBellman_discountMDP (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (κ : S → ℝ)
    (V : S → ℝ) :
    policyBellman (discountMDP P r γ κ) 1 (fun _ => ()) V =
      fun s => r s + γ * (1 - κ s) * ∑ s', P s s' * V s' := by
  rw [policyBellman_one_eq]
  funext s
  simp only [Pi.add_apply, mulVec, dotProduct, transitionMatrix, of_apply, discountMDP, mul_sum]
  exact congrArg _ (sum_congr rfl fun s' _ => by ring)

-- Its transitions are substochastic.
private theorem discountMDP_substochastic {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (r : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {κ : S → ℝ} (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∀ s, κ s ≤ 1) : (discountMDP P r γ κ).Substochastic := by
  refine ⟨fun s _ s' => ?_, fun s _ => ?_⟩
  · exact mul_nonneg (mul_nonneg hγ0 (by linarith [hκ1 s])) (nonneg_of_mem_rowStochastic hP)
  · simp only [discountMDP, ← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]
    nlinarith [hκ0 s, hκ1 s]

-- After `k` steps its rows sum to at most `γ ^ k`.
private theorem sum_transitionMatrix_pow_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (r : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {κ : S → ℝ} (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∀ s, κ s ≤ 1) (k : ℕ) (s : S) :
    ∑ s', (transitionMatrix (discountMDP P r γ κ) (fun _ => ()) ^ k) s s' ≤ γ ^ k := by
  set Q := transitionMatrix (discountMDP P r γ κ) (fun _ => ())
  have hrow : ∀ u, ∑ s', Q u s' ≤ γ := fun u => by
    simp only [Q, transitionMatrix, of_apply, discountMDP, ← mul_sum,
      sum_row_of_mem_rowStochastic hP, mul_one]
    nlinarith [hκ0 u]
  induction k generalizing s with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    have hnn := (transitionMatrix_pow_nonneg_and_sum_le
      (discountMDP_substochastic hP r hγ0 hγ1 hκ0 hκ1) (fun _ => ()) k).1
    calc ∑ s', (Q ^ (k + 1)) s s' = ∑ u, (Q ^ k) s u * ∑ s', Q u s' := by
          simp only [pow_succ, mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ u, (Q ^ k) s u * γ := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrow u) (hnn s u)
      _ ≤ γ ^ k * γ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (ih s) hγ0
      _ = γ ^ (k + 1) := (pow_succ γ k).symm

-- The values of the discount `γ (1 - κ s)` exist and are unique.
private theorem existsUnique_discount {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (r : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {κ : S → ℝ} (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∀ s, κ s ≤ 1) :
    ∃! V : S → ℝ, ∀ s, V s = r s + γ * (1 - κ s) * ∑ s', P s s' * V s' := by
  have hM := discountMDP_substochastic hP r hγ0 hγ1.le hκ0 hκ1
  have hμ : (discountMDP P r γ κ).Proper (fun _ => ()) := fun s => by
    have : Nonempty S := ⟨s⟩
    exact (sum_transitionMatrix_pow_le hP r hγ0 hγ1.le hκ0 hκ1 _ s).trans_lt
      (pow_lt_one₀ hγ0 hγ1 Fintype.card_ne_zero)
  refine ⟨sspValue (discountMDP P r γ κ) (fun _ => ()), fun s => ?_, fun V hV => ?_⟩
  · have h := congrFun (policyBellman_sspValue hM hμ) s
    rw [policyBellman_discountMDP] at h
    exact h.symm
  · refine eq_sspValue_of_policyBellman_eq hM hμ ?_
    rw [policyBellman_discountMDP]
    funext s
    exact (hV s).symm

/-- **The mean temporal-difference update of an episode of $T$ steps is, at each state, the mean
number of visits times the error for the discount $\gamma$ when the value after the cut is used, and
for the discount $\gamma(1 - \kappa(s))$ when the cut is taken for an end, with $\kappa(s)$ the
fraction of the visits to $s$ that are last steps; for $0 \le \gamma < 1$ and states that are all
visited, the only values left unchanged are those of these discounts.** Let $S$ be a finite set of
states, $P$ a stochastic matrix on $S$ (nonnegative entries, every row summing to $1$), $r$ a real
reward on $S$, $\gamma$ a real number and $\nu$ real start weights on $S$. An episode of $T$ steps
is a sequence of states $x_0, \dots, x_T$, of weight $\nu(x_0) P(x_0, x_1) \cdots P(x_{T-1}, x_T)$;
when $\nu$ is a probability law, these weights are the probabilities of the episodes of the Markov
chain of $P$ started from $\nu$. Along an episode, every step from $x_t = s$ changes the value
$V(s)$ by the error between a target and $V(s)$. The target is $r(s) + \gamma V(x_{t+1})$, except
for the last step, $t = T - 1$, when the cut is taken for an end: its target is then $r(s)$. The
mean update at $s$ is the sum over the episodes of their weight times the sum of their changes of
$V(s)$. Let $d(s) = \sum_{t < T} (\nu P^t)(s)$ be the mean number of visits to $s$,
$\ell(s) = (\nu P^{T-1})(s)$ the mean number of last steps from $s$ (read with $T - 1 = 0$ when
$T = 0$), and $\kappa(s) = \ell(s)/d(s)$ the fraction of the visits to $s$ that are last steps, with
$\kappa(s) = 0$ when $d(s) = 0$. Write $(PV)(s) = \sum_{s'} P(s, s') V(s')$. Then, for every $T$:

1. with the value after the cut, the mean update at $s$ is $d(s) (r(s) + \gamma (PV)(s) - V(s))$,
   for all real start weights;
2. if $\nu \ge 0$, when the cut is taken for an end, the mean update at $s$ is
   $d(s) (r(s) + \gamma (1 - \kappa(s)) (PV)(s) - V(s))$; in particular it is $0$ at a state that is
   never visited;
3. if $\nu \ge 0$ and $d(s) > 0$ for every $s$, the mean updates of the cut taken for an end all
   vanish exactly when $V(s) = r(s) + \gamma (1 - \kappa(s)) (PV)(s)$ for every $s$;
4. if moreover $0 \le \gamma < 1$, exactly one $V$ has all these mean updates zero;
5. if $0 \le \gamma < 1$ and $d(s) > 0$ for every $s$, the mean updates with the value after the cut
   all vanish exactly when $V$ is the value of the process with discount $\gamma$, the unique
   solution of $V(s) = r(s) + \gamma (PV)(s)$ for every $s$.

Source: derived here. Background: F. Pardo, A. Tavakoli, V. Levdik and P. Kormushev, *Time Limits in
Reinforcement Learning*, ICML 2018 (not read; unverified). -/
theorem meanUpdate_eq {ν : S → ℝ} {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {T : ℕ}
    {r : S → ℝ} {γ : ℝ} :
    (∀ V s, meanUpdate ν P T r γ true V s =
      visits ν P T s * (r s + γ * ∑ s', P s s' * V s' - V s)) ∧
    ((∀ s, 0 ≤ ν s) → ∀ V s, meanUpdate ν P T r γ false V s =
      visits ν P T s * (r s + γ * (1 - endRate ν P T s) * ∑ s', P s s' * V s' - V s)) ∧
    ((∀ s, 0 ≤ ν s) → (∀ s, 0 < visits ν P T s) → ∀ V,
      (∀ s, meanUpdate ν P T r γ false V s = 0) ↔
        ∀ s, V s = r s + γ * (1 - endRate ν P T s) * ∑ s', P s s' * V s') ∧
    ((∀ s, 0 ≤ ν s) → (∀ s, 0 < visits ν P T s) → 0 ≤ γ → γ < 1 →
      ∃! V, ∀ s, meanUpdate ν P T r γ false V s = 0) ∧
    (∀ (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), (∀ s, 0 < visits ν P T s) → ∀ V,
      (∀ s, meanUpdate ν P T r γ true V s = 0) ↔ V = Simplex.mrpValue P hP hγ0 hγ1 r) := by
  -- the updates that use the value after the cut
  have h1 : ∀ V s, meanUpdate ν P T r γ true V s =
      visits ν P T s * (r s + γ * ∑ s', P s s' * V s' - V s) := fun V s => by
    rw [meanUpdate_eq_sum hP, visits, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [true_or, ↓reduceIte]
    ring
  -- the updates that take the cut for an end
  have h2 : (∀ s, 0 ≤ ν s) → ∀ V s, meanUpdate ν P T r γ false V s =
      visits ν P T s * (r s + γ * (1 - endRate ν P T s) * ∑ s', P s s' * V s' - V s) :=
    fun hν V s => by
      have hsplit : ∀ t ∈ range T, (ν ᵥ* P ^ t) s *
          (r s - V s + if false = true ∨ t + 1 < T then γ * ∑ s', P s s' * V s' else 0) =
          (ν ᵥ* P ^ t) s * (r s - V s) + (γ * ∑ s', P s s' * V s') *
            (if t + 1 < T then (ν ᵥ* P ^ t) s else 0) := fun t _ => by
        by_cases h : t + 1 < T
        · simp only [Bool.false_eq_true, h, or_true, ↓reduceIte]
          ring
        · simp only [Bool.false_eq_true, h, or_false, ↓reduceIte]
          ring
      rw [meanUpdate_eq_sum hP, sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, ← mul_sum,
        sum_notLast hP hν, ← visits]
      ring
  -- the fixed points of the updates that take the cut for an end
  have h3 : (∀ s, 0 ≤ ν s) → (∀ s, 0 < visits ν P T s) → ∀ V,
      (∀ s, meanUpdate ν P T r γ false V s = 0) ↔
        ∀ s, V s = r s + γ * (1 - endRate ν P T s) * ∑ s', P s s' * V s' := fun hν hd V => by
    refine forall_congr' fun s => ?_
    rw [h2 hν, mul_eq_zero, or_iff_right (hd s).ne', sub_eq_zero, eq_comm]
  refine ⟨h1, h2, h3, fun hν hd hγ0 hγ1 => ?_, fun hγ0 hγ1 hd V => ?_⟩
  · obtain ⟨hκ0, hκ1⟩ := forall_and.1 (endRate_mem hP hν T)
    exact (existsUnique_congr fun V => h3 hν hd V).2 (existsUnique_discount hP r hγ0 hγ1 hκ0 hκ1)
  · have hiff : (∀ s, meanUpdate ν P T r γ true V s = 0) ↔
        ∀ s, V s = r s + γ * ∑ s', P s s' * V s' := by
      refine forall_congr' fun s => ?_
      rw [h1, mul_eq_zero, or_iff_right (hd s).ne', sub_eq_zero, eq_comm]
    rw [hiff]
    refine ⟨Simplex.eq_mrpValue hP hγ0 hγ1, fun h s => ?_⟩
    rw [h]
    exact Simplex.mrpValue_eq hP hγ0 hγ1 r s

/-- **From a stationary start $\kappa(s) = 1/T$ at every state of positive probability, so that a
time limit of $T$ steps taken for an end replaces the discount $\gamma$ by $\gamma(1 - 1/T)$.** Let
$S$ be a finite set of states, $P$ a real matrix on $S$, $\nu$ real start weights on $S$ with $\nu P
= \nu$ and $T$ a number of steps. An episode is a sequence of states $x_0, \dots, x_T$, of weight
$\nu(x_0) P(x_0, x_1) \cdots P(x_{T-1}, x_T)$. Let $d(s) = \sum_{t < T} (\nu P^t)(s)$ be the mean
number of visits to $s$, $\ell(s) = (\nu P^{T-1})(s)$ the mean number of last steps from $s$ (read
with $T - 1 = 0$ when $T = 0$), and $\kappa(s) = \ell(s)/d(s)$ the fraction of the visits to $s$
that are last steps, with $\kappa(s) = 0$ when $d(s) = 0$. For a real reward $r$ and a real number
$\gamma$, when the cut is taken for an end, every step from $x_t = s$ changes the value $V(s)$ by
$r(s) + \gamma V(x_{t+1}) - V(s)$, except for the last step, which changes it by $r(s) - V(s)$; the
mean update at $s$ is the sum over the episodes of their weight times the sum of their changes of
$V(s)$. Write $(PV)(s) = \sum_{s'} P(s, s') V(s')$. Then:

1. $d(s) = T \nu(s)$ and $\ell(s) = \nu(s)$ for every state $s$;
2. $\kappa(s) = 1/T$ wherever $\nu(s) \ne 0$, read as $0$ when $T = 0$;
3. if $P$ is stochastic, $\nu(s) > 0$ for every $s$, $T \ge 1$ and $0 \le \gamma (1 - 1/T) < 1$,
   then the mean updates with the cut taken for an end all vanish exactly when $V$ is the value of
   the process with discount $\gamma (1 - 1/T)$, the unique solution of $V(s) = r(s) + \gamma (1 -
   1/T) (PV)(s)$ for every $s$.

Source: derived here. Background: F. Pardo, A. Tavakoli, V. Levdik and P. Kormushev, *Time Limits in
Reinforcement Learning*, ICML 2018 (not read; unverified). -/
theorem stationary_start {ν : S → ℝ} {P : Matrix S S ℝ} (hν : ν ᵥ* P = ν) {T : ℕ} :
    (∀ s, visits ν P T s = T * ν s ∧ lastState ν P T s = ν s) ∧
    (∀ s, ν s ≠ 0 → endRate ν P T s = 1 / T) ∧
    (∀ (hP : P ∈ rowStochastic ℝ S), (∀ s, 0 < ν s) → 1 ≤ T → ∀ {r : S → ℝ} {γ : ℝ}
      (h0 : 0 ≤ γ * (1 - 1 / T)) (h1 : γ * (1 - 1 / T) < 1) (V : S → ℝ),
      (∀ s, meanUpdate ν P T r γ false V s = 0) ↔ V = Simplex.mrpValue P hP h0 h1 r) := by
  have hpow := MathlibExt.Probability.FiniteMarkovChainConvergence.vecMul_pow_eq_self hν
  have hd : ∀ s, visits ν P T s = T * ν s := fun s => by
    simp [visits, hpow]
  have hl : ∀ s, lastState ν P T s = ν s := fun s => by
    simp [lastState, hpow]
  have hκ : ∀ s, ν s ≠ 0 → endRate ν P T s = 1 / T := fun s hs => by
    rw [endRate, hd, hl, mul_comm, ← div_div, div_self hs]
  refine ⟨fun s => ⟨hd s, hl s⟩, hκ, fun hP hν0 hT r γ h0 h1 V => ?_⟩
  have hν' : ∀ s, 0 ≤ ν s := fun s => (hν0 s).le
  have hd' : ∀ s, 0 < visits ν P T s := fun s => by
    rw [hd]
    exact mul_pos (by exact_mod_cast hT) (hν0 s)
  rw [(meanUpdate_eq hP).2.2.1 hν' hd' V]
  have hrw : ∀ s, γ * (1 - endRate ν P T s) = γ * (1 - 1 / T) := fun s => by
    rw [hκ s (hν0 s).ne']
  simp only [hrw]
  refine ⟨Simplex.eq_mrpValue hP h0 h1, fun h s => ?_⟩
  rw [h]
  exact Simplex.mrpValue_eq hP h0 h1 r s

/-! ### Two states that alternate -/

-- The chain that alternates between two states is stochastic.
private theorem swap_mem : !![(0 : ℝ), 1; 1, 0] ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp [Fin.sum_univ_two]

-- The uniform start is stationary for it.
private theorem swap_stationary :
    (fun _ => (1 / 2 : ℝ)) ᵥ* !![(0 : ℝ), 1; 1, 0] = fun _ => 1 / 2 := by
  funext i
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]

-- Its equations for the values with a discount `β`.
private theorem swap_values {r V : Fin 2 → ℝ} {β : ℝ}
    (h : ∀ s, V s = r s + β * ∑ s', !![(0 : ℝ), 1; 1, 0] s s' * V s') :
    V 0 = r 0 + β * V 1 ∧ V 1 = r 1 + β * V 0 := by
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.sum_univ_two, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    zero_mul, cons_val_one, one_mul, zero_add, add_zero] at h0 h1
  exact ⟨h0, h1⟩

-- Its values when the cut is taken for an end, with episodes of `10` steps and `γ = 9/10`.
private theorem swap_cut_values {r V : Fin 2 → ℝ}
    (hV : ∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 r (9 / 10) false V s = 0) :
    V 0 = r 0 + 81 / 100 * V 1 ∧ V 1 = r 1 + 81 / 100 * V 0 := by
  obtain ⟨hdl, hκ, -⟩ := stationary_start (T := 10) swap_stationary
  have hd : ∀ s, 0 < visits (fun _ => (1 / 2 : ℝ)) !![0, 1; 1, 0] 10 s := fun s => by
    rw [(hdl s).1]
    norm_num
  have h := ((meanUpdate_eq swap_mem).2.2.1 (fun _ => by norm_num) hd V).1 hV
  have hκ' : ∀ s, endRate (fun _ => (1 / 2 : ℝ)) !![0, 1; 1, 0] 10 s = 1 / 10 := fun s => by
    rw [hκ s (by norm_num)]
    norm_num
  simp only [hκ'] at h
  have := swap_values (β := 9 / 10 * (1 - 1 / 10)) h
  constructor <;> linarith [this.1, this.2]

-- Its values with the value after the cut, with episodes of `10` steps and `γ = 9/10`.
private theorem swap_true_values {r W : Fin 2 → ℝ}
    (hW : ∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 r (9 / 10) true W s = 0) :
    W 0 = r 0 + 9 / 10 * W 1 ∧ W 1 = r 1 + 9 / 10 * W 0 := by
  obtain ⟨hdl, -, -⟩ := stationary_start (T := 10) swap_stationary
  have h : ∀ s, W s = r s + 9 / 10 * ∑ s', !![(0 : ℝ), 1; 1, 0] s s' * W s' := fun s => by
    have hs := hW s
    rw [(meanUpdate_eq swap_mem).1, (hdl s).1] at hs
    have h' := (mul_eq_zero.1 hs).resolve_left (by norm_num)
    linarith
  exact swap_values h

/-- **With $\gamma = 9/10$ and episodes of $10$ steps from a stationary start, a cut taken for an
end makes a reward $1$ now worth more than a reward $6/5$ one step later, while the true values say
the opposite.** Take two states that alternate, $P(1, 2) = P(2, 1) = 1$, the uniform start, which is
stationary, episodes of $T = 10$ steps and $\gamma = 9/10$, so that $\gamma (1 - 1/T) = 81/100$. For
a reward $r$, every step from a state $s$ to $s'$ changes the value $V(s)$ by $r(s) + \gamma V(s') -
V(s)$; when the cut is taken for an end, the last step of an episode changes it by $r(s) - V(s)$
instead. The mean update at $s$ is the mean over the episodes of the sum of the changes of $V(s)$.
Compare the reward $1$ at the first state and $0$ at the second, a reward $1$ now, with the reward
$0$ at the first state and $6/5$ at the second, a reward $6/5$ one step later. Let $V_1$ and $V_2$
be values at which all the mean updates vanish when the cut is taken for an end, for the first and
the second reward, and let $W_1$ and $W_2$ be values at which they all vanish when the value after
the cut is used. Then at the first state $V_1 = 10000/3439$ is larger than $V_2 = 9720/3439$, while
$W_1 = 100/19$ is smaller than $W_2 = 108/19$.

Source: derived here. Background: F. Pardo, A. Tavakoli, V. Levdik and P. Kormushev, *Time Limits in
Reinforcement Learning*, ICML 2018 (not read; unverified). -/
theorem best_choice_changes {V₁ V₂ W₁ W₂ : Fin 2 → ℝ}
    (hV₁ : ∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![1, 0] (9 / 10) false V₁ s = 0)
    (hV₂ : ∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![0, 6 / 5] (9 / 10) false V₂ s = 0)
    (hW₁ : ∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![1, 0] (9 / 10) true W₁ s = 0)
    (hW₂ : ∀ s, meanUpdate (fun _ => 1 / 2) !![0, 1; 1, 0] 10 ![0, 6 / 5] (9 / 10) true W₂ s = 0) :
    V₂ 0 < V₁ 0 ∧ W₁ 0 < W₂ 0 ∧ V₁ 0 = 10000 / 3439 ∧ V₂ 0 = 9720 / 3439 ∧
      W₁ 0 = 100 / 19 ∧ W₂ 0 = 108 / 19 := by
  obtain ⟨a1, a2⟩ := swap_cut_values hV₁
  obtain ⟨b1, b2⟩ := swap_cut_values hV₂
  obtain ⟨c1, c2⟩ := swap_true_values hW₁
  obtain ⟨d1, d2⟩ := swap_true_values hW₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a1 a2 b1 b2 c1 c2 d1 d2
  have hV₁0 : V₁ 0 = 10000 / 3439 := by linarith
  have hV₂0 : V₂ 0 = 9720 / 3439 := by linarith
  have hW₁0 : W₁ 0 = 100 / 19 := by linarith
  have hW₂0 : W₂ 0 = 108 / 19 := by linarith
  refine ⟨?_, ?_, hV₁0, hV₂0, hW₁0, hW₂0⟩
  · rw [hV₁0, hV₂0]
    norm_num
  · rw [hW₁0, hW₂0]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.TimeLimits
