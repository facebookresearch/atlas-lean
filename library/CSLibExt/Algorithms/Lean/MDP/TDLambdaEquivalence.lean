/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Offline TD(λ): the forward and backward views

Let `S` be a type of states, `V : S → ℝ` a value function, `γ` and `λ` real numbers, and
`s 0, …, s n` a trajectory of states with rewards `r 0, …, r (n - 1)`, the reward `r k` being
received on the transition from `s k` to `s (k + 1)`. The `λ`-return of time `t` averages the
`m`-step returns of time `t` with the weights `(1 - λ) λ ^ (m - 1)`, the remaining weight going to
the return to the end of the trajectory, which bootstraps with `V (s n)`.

The `λ`-return minus `V (s t)` is the sum of the temporal-difference errors
`δ k = r k + γ V (s (k + 1)) - V (s k)` of the steps `k ≥ t`, discounted by `(γ λ) ^ (k - t)`:
this is the forward view of TD(`λ`). Exchanging the order of summation turns it into the backward
view: over the trajectory, the TD errors weighted by the accumulating eligibility traces of a state
add up to the `λ`-return errors at the visits of that state. So the offline TD(`λ`) update with
accumulating traces and the offline `λ`-return update change every value by the same amount.

## Main definitions

* `lambdaReturn`: the `λ`-return of a trajectory.
* The TD errors, the `m`-step returns and the accumulating traces, undocumented helpers.

## Main statements

* `lambdaReturn_forward_backward`: the recursion of the `λ`-return, the forward view and the
  backward view.

## Implementation notes

States and rewards are sequences indexed by `ℕ`, of which only the first `n + 1` states and the
first `n` rewards matter at times `t ≤ n`. The identities are algebraic: they hold for every real
`γ` and `λ`, every value function and every trajectory, with no Markov decision process behind
them.

## References

* R. S. Sutton, *Learning to predict by the methods of temporal differences*, Machine Learning,
  1988 (not read; unverified).
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT
  Press, 2018 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TDLambda

open Finset

variable {S : Type*}

/- The temporal-difference error `r k + γ V (s (k + 1)) - V (s k)` of step `k`. -/
@[nolint docBlame]
noncomputable def tdError (V : S → ℝ) (γ : ℝ) (s : ℕ → S) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  r k + γ * V (s (k + 1)) - V (s k)

/- The `m`-step return from time `t`: `∑_{k < m} γ ^ k r (t + k) + γ ^ m V (s (t + m))`. -/
@[nolint docBlame]
noncomputable def nStepReturn (V : S → ℝ) (γ : ℝ) (s : ℕ → S) (r : ℕ → ℝ) (t m : ℕ) : ℝ :=
  ∑ k ∈ range m, γ ^ k * r (t + k) + γ ^ m * V (s (t + m))

/-- **λ-return of a trajectory.** Let $S$ be a set of states, $V : S \to \mathbb{R}$ a value
function, $\gamma$ and $\lambda$ real numbers and $n$ a natural number, and let
$s_0, \dots, s_n \in S$ and $r_0, \dots, r_{n-1} \in \mathbb{R}$ be a trajectory of $n$
transitions, the reward $r_k$ being received on the transition from $s_k$ to $s_{k+1}$. For a time
$t$ and $m \le n - t$, the $m$-step return of time $t$ is

$$G^{(m)}_t = \sum_{k=0}^{m-1} \gamma^k r_{t+k} + \gamma^m V(s_{t+m}).$$

The λ-return of a time $t < n$ is

$$G^\lambda_t = (1 - \lambda) \sum_{m=1}^{n-t-1} \lambda^{m-1} G^{(m)}_t
  + \lambda^{n-t-1} G^{(n-t)}_t,$$

the average of the $m$-step returns with the weights $(1 - \lambda)\lambda^{m-1}$, the remaining
weight $\lambda^{n-t-1}$ going to the return $G^{(n-t)}_t$ to the end of the trajectory, and
$G^\lambda_t = V(s_t)$ for $t \ge n$. An episode that ends in a terminal state $s_n$ takes
$V(s_n) = 0$; a trajectory cut off before the end of an episode bootstraps with $V(s_n)$. The
definition takes every real $\gamma$ and $\lambda$. In the formal statement the states and the
rewards are sequences indexed by $\mathbb{N}$, of which only $s_0, \dots, s_n$ and
$r_0, \dots, r_{n-1}$ enter when $t \le n$ (for $t > n$ the value is $V(s_t)$).

Source: derived here. Background: R. S. Sutton, *Learning to predict by the methods of temporal
differences*, Machine Learning, 1988 (not read; unverified); R. S. Sutton and A. G. Barto,
*Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018 (not read;
unverified). -/
noncomputable def lambdaReturn (V : S → ℝ) (γ lam : ℝ) (s : ℕ → S) (r : ℕ → ℝ) (n t : ℕ) : ℝ :=
  (1 - lam) * ∑ m ∈ range (n - t - 1), lam ^ m * nStepReturn V γ s r t (m + 1) +
    lam ^ (n - t - 1) * nStepReturn V γ s r t (n - t)

/- The accumulating eligibility trace of the state `x` after step `k`:
`∑_{j ≤ k} (γ λ) ^ (k - j) 1{s j = x}`. -/
@[nolint docBlame]
noncomputable def accumulatingTrace [DecidableEq S] (γ lam : ℝ) (s : ℕ → S) (k : ℕ) (x : S) :
    ℝ :=
  ∑ j ∈ range (k + 1), (γ * lam) ^ (k - j) * if s j = x then 1 else 0

-- One more step: the `(m + 1)`-step return of time `t` from the `m`-step return of time `t + 1`.
private theorem nStepReturn_succ (V : S → ℝ) (γ : ℝ) (s : ℕ → S) (r : ℕ → ℝ) (t m : ℕ) :
    nStepReturn V γ s r t (m + 1) = r t + γ * nStepReturn V γ s r (t + 1) m := by
  simp only [nStepReturn, sum_range_succ', pow_zero, one_mul, add_zero, mul_add, mul_sum]
  have h1 : ∀ k, γ ^ (k + 1) * r (t + (k + 1)) = γ * (γ ^ k * r (t + 1 + k)) := fun k => by
    rw [show t + (k + 1) = t + 1 + k by ring]
    ring
  have h2 : γ ^ (m + 1) * V (s (t + (m + 1))) = γ * (γ ^ m * V (s (t + 1 + m))) := by
    rw [show t + (m + 1) = t + 1 + m by ring]
    ring
  simp only [h1, h2]
  ring

-- At the end of the trajectory and after it, the λ-return is the value of the state.
private theorem lambdaReturn_of_le (V : S → ℝ) (γ lam : ℝ) (s : ℕ → S) (r : ℕ → ℝ) {n t : ℕ}
    (h : n ≤ t) : lambdaReturn V γ lam s r n t = V (s t) := by
  simp [lambdaReturn, Nat.sub_eq_zero_of_le h, nStepReturn]

-- The recursion of the λ-return.
private theorem lambdaReturn_of_lt (V : S → ℝ) (γ lam : ℝ) (s : ℕ → S) (r : ℕ → ℝ) {n t : ℕ}
    (h : t < n) : lambdaReturn V γ lam s r n t =
      r t + γ * ((1 - lam) * V (s (t + 1)) + lam * lambdaReturn V γ lam s r n (t + 1)) := by
  obtain ⟨D, hD⟩ : ∃ D, n - (t + 1) = D := ⟨_, rfl⟩
  have h1 : n - t = D + 1 := by omega
  have h2 : n - t - 1 = D := by omega
  rw [lambdaReturn, lambdaReturn, h2, h1, hD]
  have hsum : ∀ N, ∑ m ∈ range N, lam ^ m * nStepReturn V γ s r t (m + 1) =
      ∑ m ∈ range N, lam ^ m * (r t + γ * nStepReturn V γ s r (t + 1) m) :=
    fun N => sum_congr rfl fun m _ => by rw [nStepReturn_succ]
  have h0 : nStepReturn V γ s r (t + 1) 0 = V (s (t + 1)) := by simp [nStepReturn]
  rw [hsum, nStepReturn_succ V γ s r t D]
  rcases D with _ | E
  · simp only [range_zero, sum_empty, mul_zero, zero_add, pow_zero, one_mul, Nat.zero_sub, h0]
    ring
  · simp only [Nat.add_sub_cancel]
    rw [sum_range_succ']
    have hg : (1 - lam) * ∑ m ∈ range E, lam ^ m = 1 - lam ^ E := mul_neg_geom_sum lam E
    have hsplit :
        ∑ m ∈ range E, lam ^ (m + 1) * (r t + γ * nStepReturn V γ s r (t + 1) (m + 1)) =
        lam * r t * ∑ m ∈ range E, lam ^ m +
          γ * lam * ∑ m ∈ range E, lam ^ m * nStepReturn V γ s r (t + 1) (m + 1) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
    rw [hsplit, h0]
    linear_combination (lam * r t) * hg

-- The λ-return error, as a discounted sum of TD errors indexed from `0`.
private theorem lambdaReturn_sub_eq_sum_range (V : S → ℝ) (γ lam : ℝ) (s : ℕ → S) (r : ℕ → ℝ)
    (n : ℕ) : ∀ d t, n - t = d → lambdaReturn V γ lam s r n t - V (s t) =
      ∑ j ∈ range d, (γ * lam) ^ j * tdError V γ s r (t + j) := by
  intro d
  induction d with
  | zero =>
    intro t h
    rw [lambdaReturn_of_le V γ lam s r (by omega), sub_self, range_zero, sum_empty]
  | succ d ih =>
    intro t h
    rw [lambdaReturn_of_lt V γ lam s r (by omega), sum_range_succ', pow_zero, one_mul,
      add_zero]
    have hrec := ih (t + 1) (by omega)
    have hshift : ∑ j ∈ range d, (γ * lam) ^ (j + 1) * tdError V γ s r (t + (j + 1)) =
        γ * lam * ∑ j ∈ range d, (γ * lam) ^ j * tdError V γ s r (t + 1 + j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show t + (j + 1) = t + 1 + j by ring]
      ring
    rw [hshift, ← hrec, tdError]
    ring

/-- **Forward and backward views of offline TD(λ).** Let $S$ be a set of states,
$V : S \to \mathbb{R}$ a value function, $\gamma$ and $\lambda$ real numbers and $n$ a natural
number, and let $s_0, \dots, s_n \in S$ and $r_0, \dots, r_{n-1} \in \mathbb{R}$ be a trajectory
of $n$ transitions, the reward $r_k$ being received on the transition from $s_k$ to $s_{k+1}$. For
a step $k < n$ let $\delta_k = r_k + \gamma V(s_{k+1}) - V(s_k)$ be its temporal-difference error,
and for a state $x$ let

$$e_k(x) = \sum_{j=0}^{k} (\gamma\lambda)^{k-j} \mathbf{1}\{s_j = x\}$$

be the accumulating eligibility trace of $x$ after step $k$. For a time $t$ and $m \le n - t$ let
$G^{(m)}_t = \sum_{i=0}^{m-1} \gamma^i r_{t+i} + \gamma^m V(s_{t+m})$ be the $m$-step return of time
$t$, and let the λ-return of time $t$ be

$$G^\lambda_t = (1 - \lambda) \sum_{m=1}^{n-t-1} \lambda^{m-1} G^{(m)}_t
  + \lambda^{n-t-1} G^{(n-t)}_t$$

for $t < n$, and $G^\lambda_t = V(s_t)$ for $t \ge n$. Then:

1. $G^\lambda_t = r_t + \gamma\bigl((1 - \lambda) V(s_{t+1}) + \lambda G^\lambda_{t+1}\bigr)$
   for every $t < n$;
2. (forward view) $G^\lambda_t - V(s_t) = \sum_{k=t}^{n-1} (\gamma\lambda)^{k-t} \delta_k$ for every
   time $t$, the sum being empty for $t \ge n$;
3. (backward view) for every state $x$,
   $\sum_{k=0}^{n-1} \delta_k\, e_k(x)
   = \sum_{t=0}^{n-1} (G^\lambda_t - V(s_t))\, \mathbf{1}\{s_t = x\}$.

For a step size $\alpha$, the offline TD(λ) update with accumulating traces changes the value of
each state $x$ to $V(x) + \alpha \sum_{k} \delta_k e_k(x)$, and the offline λ-return update to
$V(x) + \alpha \sum_{t} (G^\lambda_t - V(s_t)) \mathbf{1}\{s_t = x\}$; statement 3 says that the
two coincide. The statements hold for every real $\gamma$ and $\lambda$. In the formal statement
the states and the rewards are sequences indexed by $\mathbb{N}$, of which only $s_0, \dots, s_n$
and $r_0, \dots, r_{n-1}$ enter at times $t \le n$.

Source: derived here, except for statement 2 with $\lambda = 1$, where the λ-return is the return
to the end of the trajectory: L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward,
Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg and K. Kavukcuoglu, *IMPALA: Scalable
Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, ICML 2018, PMLR 80,
Section 4.1, equation (2) (p. 1409) (not read; unverified). Background: R. S. Sutton, *Learning to
predict by the methods of temporal differences*, Machine Learning, 1988 (not read; unverified);
R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT
Press, 2018 (not read; unverified). -/
theorem lambdaReturn_forward_backward [DecidableEq S] (V : S → ℝ) (γ lam : ℝ) (s : ℕ → S)
    (r : ℕ → ℝ) (n : ℕ) :
    (∀ t, t < n → lambdaReturn V γ lam s r n t =
        r t + γ * ((1 - lam) * V (s (t + 1)) + lam * lambdaReturn V γ lam s r n (t + 1))) ∧
      (∀ t, lambdaReturn V γ lam s r n t - V (s t) =
        ∑ k ∈ Ico t n, (γ * lam) ^ (k - t) * tdError V γ s r k) ∧
      ∀ x, ∑ k ∈ range n, tdError V γ s r k * accumulatingTrace γ lam s k x =
        ∑ t ∈ range n,
          (lambdaReturn V γ lam s r n t - V (s t)) * if s t = x then 1 else 0 := by
  have hfwd : ∀ t, lambdaReturn V γ lam s r n t - V (s t) =
      ∑ k ∈ Ico t n, (γ * lam) ^ (k - t) * tdError V γ s r k := by
    intro t
    rw [lambdaReturn_sub_eq_sum_range V γ lam s r n (n - t) t rfl, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  refine ⟨fun t h => lambdaReturn_of_lt V γ lam s r h, hfwd, fun x => ?_⟩
  simp only [hfwd, sum_mul, accumulatingTrace, mul_sum]
  rw [range_eq_Ico, sum_Ico_Ico_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [range_eq_Ico]
  exact sum_congr rfl fun j _ => by ring

end Cslib.Algorithms.Lean.MarkovDecision.TDLambda
