/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# Batch TD(0): fixed points, error bounds and a sufficient condition for convergence

A batch of transitions `(x i, r i, y i)`, indexed by a finite type `ι`, gives each state `s` the
number `N(s) = visits x s` of transitions that start at `s`. Batch TD(0) with step `α` sweeps the
whole batch and then updates every state (`tdStep`): `V' s = V s + α * ∑_{i : x i = s} (r i + γ * V
(y i) - V s)`.

For `0 ≤ γ < 1`, the empirical process (`empKernel`, `empReward`) has, at a visited state, the
frequencies of the next states and the mean reward among the transitions starting at that state; an
unvisited state is absorbing, with reward `(1 - γ) * V₀ s`, so that its value is `V₀ s`.

## Main results

* `eq_mrpValue_empirical_iff`: for `0 ≤ γ < 1`, among functions equal to `V₀` at the unvisited
  states, the value `mrpValue` of the empirical process is the unique solution of the empirical
  Bellman equation at the visited states and, for each `α ≠ 0`, the unique fixed point of a sweep of
  batch TD(0).
* `norm_tdStep_iterate_sub_le`: for `0 ≤ γ < 1` and `α ≥ 0`, after `k` sweeps from `V₀` the sup-norm
  error is at most `c^k` times the initial error whenever `|1 - α N(s)| + γ α N(s) ≤ c` at every
  visited state. When `α N(s) ≤ 1` at every state, one may take `c = 1 - α n (1 - γ)` for any
  natural number `n` bounded above by every positive visit count. If `α > 0` and `α N(s) (1 + γ) <
  2` at every state, the iterates converge geometrically to the empirical value. If no state is
  visited, the error is zero throughout.

## Implementation notes

The error `e = V - Vhat` of a function equal to `V₀` at the unvisited states is mapped by one sweep
to `(1 - α N(s)) e(s) + α γ ∑_{i : x i = s} e(y i)` (`tdStep_sub`), since `Vhat` is a fixed point of
the sweep (`sum_tdError_eq_zero`). The functions are compared in the sup norm of `S → ℝ`.

## References

* R. S. Sutton, *Learning to Predict by the Methods of Temporal Differences*, Machine Learning 3(1),
  9–44, 1988 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BatchTemporalDifference

open Finset Matrix Filter Topology
open Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]

/-- **Number of visits of a state in a batch of transitions.** For a finite set $I$ of indices, a
set $S$ of states, the starting states $x_i \in S$ of a batch of transitions $i \in I$ and a state
$s \in S$, the number of visits of $s$ is $N(s) = \#\{i \in I : x_i = s\}$, the number of
transitions of the batch that start at $s$.

Source: introduced here. -/
def visits (x : ι → S) (s : S) : ℕ := #{i | x i = s}

/-- **One sweep of batch TD(0) over a batch of transitions.** For a finite set $S$ of states, a
batch of transitions $(x_i, r_i, y_i)_{i \in I}$ indexed by a finite set $I$, with starting states
$x_i \in S$, real rewards $r_i$ and next states $y_i \in S$, real numbers $\gamma$ (the discount)
and $\alpha$ (the step), and real values $V$ on $S$, the sweep gives the values
$$V'(s) = V(s) + \alpha \sum_{i \in I : x_i = s} \bigl(r_i + \gamma V(y_i) - V(s)\bigr),$$
so that $V'(s) = V(s)$ at a state $s$ from which no transition of the batch starts.

Source: adapted from the temporal-difference update with $\lambda = 0$ of R. S. Sutton, *Learning to
Predict by the Methods of Temporal Differences*, Machine Learning 3(1), 9–44, 1988 (not read;
unverified). Here the predictions are tabular, the transitions carry rewards and a discount is used;
the updates of all the transitions of the batch are added before the values change. -/
noncomputable def tdStep (x : ι → S) (r : ι → ℝ) (y : ι → S) (γ α : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s => V s + α * ∑ i with x i = s, (r i + γ * V (y i) - V s)

/-- **Empirical transition matrix of a batch of transitions.** For a finite set $S$ of states and a
batch of transitions indexed by a finite set $I$, with starting states $x_i \in S$ and next states
$y_i \in S$, let $N(s)$ be the number of transitions that start at $s$. The empirical transition
matrix is $\hat P(s, s') = \#\{i \in I : x_i = s,\ y_i = s'\} / N(s)$ when $N(s) > 0$, the frequency
of the next state $s'$ among the transitions from $s$; when $N(s) = 0$, the state $s$ is absorbing:
$\hat P(s, s) = 1$ and $\hat P(s, s') = 0$ for $s' \ne s$.

Source: introduced here. -/
noncomputable def empKernel (x y : ι → S) : Matrix S S ℝ := fun s s' =>
  if visits x s = 0 then (if s' = s then 1 else 0)
  else (#{i | x i = s ∧ y i = s'} : ℝ) / visits x s

/-- **Empirical reward of a batch of transitions.** For a finite set $S$ of states, a batch of
transitions indexed by a finite set $I$, with starting states $x_i \in S$ and real rewards $r_i$, a
real number $\gamma$ and real values $V_0$ on $S$, let $N(s)$ be the number of transitions that
start at $s$. The empirical reward of $s$ is the mean reward $\hat r(s) = \frac{1}{N(s)} \sum_{i \in
I : x_i = s} r_i$ of the transitions from $s$ when $N(s) > 0$, and $(1 - \gamma) V_0(s)$ when $N(s)
= 0$, so that, for $0 \le \gamma < 1$, the value of an unvisited state, which the empirical
transition matrix makes absorbing, is $V_0(s)$.

Source: introduced here. -/
noncomputable def empReward (x : ι → S) (r : ι → ℝ) (γ : ℝ) (V₀ : S → ℝ) : S → ℝ := fun s =>
  if visits x s = 0 then (1 - γ) * V₀ s else (∑ i with x i = s, r i) / visits x s

-- Grouping the transitions from `s` by their next state.
private theorem sum_comp_next (x y : ι → S) (s : S) (V : S → ℝ) :
    ∑ s', (#{i | x i = s ∧ y i = s'} : ℝ) * V s' = ∑ i with x i = s, V (y i) := by
  rw [← sum_fiberwise' (univ.filter fun i => x i = s) y V]
  refine sum_congr rfl fun s' _ => ?_
  rw [sum_const, nsmul_eq_mul, filter_filter]

/-- **The empirical transition matrix of a batch of transitions is row-stochastic.** For a finite
set $S$ of states and a batch of transitions indexed by a finite set $I$, with starting states
$x_i \in S$ and next states $y_i \in S$, let $N(s)$ be the number of transitions that start at $s$,
and let $\hat P(s, s') = \#\{i \in I : x_i = s,\ y_i = s'\} / N(s)$ when $N(s) > 0$, and
$\hat P(s, s') = 1$ if $s' = s$ and $0$ otherwise when $N(s) = 0$. Then every entry of $\hat P$ is
nonnegative and every row of $\hat P$ sums to $1$.

Source: derived here. -/
theorem empKernel_mem (x y : ι → S) : empKernel x y ∈ rowStochastic ℝ S := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun s s' => ?_, fun s => ?_⟩
  · unfold empKernel
    split_ifs <;> positivity
  · unfold empKernel
    split_ifs with h
    · simp
    · have := sum_comp_next x y s fun _ => 1
      simp only [mul_one, sum_const, nsmul_eq_mul] at this
      rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast h), this]
      simp [visits]

-- The empirical Bellman operator at a visited state is the mean of `r i + γ V (y i)`.
private theorem empBellman_eq (x : ι → S) (r : ι → ℝ) (y : ι → S) (γ : ℝ) (V₀ V : S → ℝ)
    {s : S} (hs : visits x s ≠ 0) :
    empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * V s' =
      (∑ i with x i = s, (r i + γ * V (y i))) / visits x s := by
  have hN : (visits x s : ℝ) ≠ 0 := by exact_mod_cast hs
  simp only [empReward, empKernel, hs, ite_false, div_mul_eq_mul_div, ← sum_div,
    sum_comp_next, sum_add_distrib, ← mul_sum]
  field_simp

-- The value of the empirical process equals `V₀` at the unvisited states.
private theorem value_of_visits_eq_zero (x : ι → S) (r : ι → ℝ) (y : ι → S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V₀ : S → ℝ) {s : S} (hs : visits x s = 0) :
    mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀) s = V₀ s := by
  have h := mrpValue_eq (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀) s
  simp only [empReward, empKernel, hs, ite_true, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ] at h
  have : (1 - γ) * (mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1
      (empReward x r γ V₀) s - V₀ s) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))

/-- **For $0 \le \gamma < 1$ and $\alpha \ne 0$, the value of the empirical process is the unique
fixed point of batch TD(0) among functions agreeing with the initial values at unvisited states.**
Let $S$ be a finite set of states, $0 \le \gamma < 1$ a discount, $V_0 : S \to \mathbb R$ initial
values, and $(x_i, r_i, y_i)$, for $i$ in a finite set, a batch of transitions: a state, a reward
and a next state. Let $N(s)$ be the number of transitions with $x_i = s$. At a visited state
($N(s) > 0$) let $\hat r(s)$ be the mean of the rewards $r_i$ with $x_i = s$ and $\hat P(s, s')$ the
fraction of them with $y_i = s'$; at an unvisited state let $\hat P(s, \cdot)$ be the point mass at
$s$ and $\hat r(s) = (1 - \gamma) V_0(s)$, so that the state is absorbing with value $V_0(s)$. Then:

1. at a visited state, for every $V : S \to \mathbb R$,
   $\hat r(s) + \gamma \sum_{s'} \hat P(s, s') V(s')$ is the mean of $r_i + \gamma V(y_i)$ over
   the transitions with $x_i = s$;
2. a function $V$ equals $V_0$ at the unvisited states and satisfies
   $V(s) = \hat r(s) + \gamma \sum_{s'} \hat P(s, s') V(s')$ at the visited ones if and only if it
   is the value $\hat V$ of the Markov reward process with transitions $\hat P$ and rewards
   $\hat r$, the unique solution of $\hat V = \hat r + \gamma \hat P \hat V$;
3. for every step $\alpha \ne 0$, a function $V$ that equals $V_0$ at the unvisited states is
   unchanged by the update
   $V(s) \mapsto V(s) + \alpha \sum_{i : x_i = s} (r_i + \gamma V(y_i) - V(s))$ of batch TD(0) if
   and only if $V = \hat V$.

Source: for absorbing Markov chains with linearly independent observation vectors, that linear
TD(0), updated after each presentation of a fixed training set and with small steps, converges to
the predictions that are optimal for the maximum-likelihood model of the data is known: R. S.
Sutton, *Learning to Predict by the Methods of Temporal Differences*, Machine Learning 3(1), 9–44,
1988 (not read; unverified). Derived here: the form with a discount, rewards on the transitions and
prescribed values at the unvisited states, with its proof. -/
theorem eq_mrpValue_empirical_iff (x : ι → S) (r : ι → ℝ) (y : ι → S) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (V₀ : S → ℝ) :
    (∀ V : S → ℝ, ∀ s, visits x s ≠ 0 →
      empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * V s' =
        (∑ i with x i = s, (r i + γ * V (y i))) / visits x s) ∧
    (∀ V : S → ℝ, ((∀ s, visits x s = 0 → V s = V₀ s) ∧
      ∀ s, visits x s ≠ 0 → V s = empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * V s') ↔
      V = mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀)) ∧
    ∀ α : ℝ, α ≠ 0 → ∀ V : S → ℝ, (∀ s, visits x s = 0 → V s = V₀ s) →
      (tdStep x r y γ α V = V ↔
        V = mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀)) := by
  have key : ∀ V : S → ℝ, ((∀ s, visits x s = 0 → V s = V₀ s) ∧
      ∀ s, visits x s ≠ 0 → V s = empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * V s') ↔
      V = mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀) := by
    refine fun V => ⟨fun ⟨h0, h1⟩ => eq_mrpValue (empKernel_mem x y) hγ0 hγ1 fun s => ?_, ?_⟩
    · by_cases hs : visits x s = 0
      · simp only [empReward, empKernel, hs, ite_true, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, h0 s hs]
        ring
      · exact h1 s hs
    · rintro rfl
      exact ⟨fun s hs => value_of_visits_eq_zero x r y hγ0 hγ1 V₀ hs,
        fun s _ => mrpValue_eq (empKernel_mem x y) hγ0 hγ1 _ s⟩
  refine ⟨fun V s hs => empBellman_eq x r y γ V₀ V hs, key, fun α hα V hV => ?_⟩
  have hsum : ∀ s, visits x s ≠ 0 → (∑ i with x i = s, (r i + γ * V (y i) - V s) = 0 ↔
      V s = empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * V s') := by
    intro s hs
    rw [empBellman_eq x r y γ V₀ V hs, eq_div_iff (by exact_mod_cast hs), sum_sub_distrib,
      sum_const, nsmul_eq_mul, sub_eq_zero, visits, mul_comm, eq_comm]
  rw [← key V]
  refine ⟨fun h => ⟨hV, fun s hs => (hsum s hs).1 ?_⟩, fun h => funext fun s => ?_⟩
  · have h1 : α * ∑ i with x i = s, (r i + γ * V (y i) - V s) = 0 := by
      have h2 := congrFun h s
      simp only [tdStep] at h2
      linarith
    exact (mul_eq_zero.1 h1).resolve_left hα
  · simp only [tdStep]
    by_cases hs : visits x s = 0
    · rw [visits, card_eq_zero] at hs
      rw [hs, sum_empty, mul_zero, add_zero]
    · rw [(hsum s hs).2 (h.2 s hs), mul_zero, add_zero]

-- A solution of the empirical Bellman equation is a fixed point of the sweep.
private theorem sum_tdError_eq_zero (x : ι → S) (r : ι → ℝ) (y : ι → S) (γ : ℝ) (V₀ W : S → ℝ)
    (hW : ∀ s, W s = empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * W s') (s : S) :
    ∑ i with x i = s, (r i + γ * W (y i) - W s) = 0 := by
  by_cases hs : visits x s = 0
  · rw [visits, card_eq_zero] at hs
    rw [hs, sum_empty]
  · have h := hW s
    rw [empBellman_eq x r y γ V₀ _ hs, eq_div_iff (by exact_mod_cast hs)] at h
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [visits] at h
    linarith

-- One sweep maps the error `V - W` to `(1 - α N(s)) e(s) + α γ ∑_{i : x i = s} e(y i)`.
private theorem tdStep_sub (x : ι → S) (r : ι → ℝ) (y : ι → S) (γ : ℝ) (V₀ W : S → ℝ)
    (hW : ∀ s, W s = empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * W s') (α : ℝ)
    (V : S → ℝ) (s : S) :
    tdStep x r y γ α V s - W s =
      (1 - α * visits x s) * (V s - W s) + α * γ * ∑ i with x i = s, (V (y i) - W (y i)) := by
  have h := sum_tdError_eq_zero x r y γ V₀ W hW s
  have e : ∑ i with x i = s, (r i + γ * V (y i) - V s) =
      ∑ i with x i = s, (r i + γ * W (y i) - W s) +
        (γ * ∑ i with x i = s, (V (y i) - W (y i)) - visits x s * (V s - W s)) := by
    rw [mul_sum, visits, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [tdStep, e, h, zero_add]
  ring

/-- **Error bounds for batch TD(0) with $0 \le \gamma < 1$ and $\alpha \ge 0$, and geometric
convergence to the empirical value when $\alpha > 0$ and $\alpha N(s)(1 + \gamma) < 2$ at every
state.** Let $S$ be a finite set of states, $0 \le \gamma < 1$ a discount, $V_0 : S \to \mathbb R$
initial values, and $(x_i, r_i, y_i)$, for $i$ in a finite set, a batch of transitions: a state, a
reward and a next state. Let $N(s)$ be the number of transitions with $x_i = s$, and let $\hat V$ be
the value of the empirical process: the unique function on $S$ that equals $V_0(s)$ when $N(s) = 0$
and otherwise satisfies $$\hat V(s) = \frac{1}{N(s)} \sum_{i : x_i = s} \bigl(r_i + \gamma \hat
V(y_i)\bigr).$$ Let $\alpha \ge 0$, and let batch TD(0) start from $V_0$ and update $$V_{k+1}(s) =
V_k(s) + \alpha \sum_{i : x_i = s} \bigl(r_i + \gamma V_k(y_i) - V_k(s)\bigr).$$ Write $\|V\| =
\max_{s \in S} |V(s)|$ when $S$ is nonempty and $\|V\| = 0$ when $S$ is empty. Then:

1. if $|1 - \alpha N(s)| + \gamma \alpha N(s) \le c$ at every visited state, then
   $\|V_k - \hat V\| \le c^k \|V_0 - \hat V\|$ for every $k$;
2. if $\alpha N(s) \le 1$ at every state and $n$ is a natural number with $n \le N(s)$ at every
   visited state, for instance $n = 1$, then
   $\|V_k - \hat V\| \le (1 - \alpha n (1 - \gamma))^k \|V_0 - \hat V\|$ for every $k$;
3. if $\alpha > 0$ and $\alpha N(s) (1 + \gamma) < 2$ at every state, then $V_k$ converges to
   $\hat V$.

Source: for absorbing Markov chains with linearly independent observation vectors, that linear
TD(0), updated after each presentation of a fixed training set and with small steps, converges to
the predictions that are optimal for the maximum-likelihood model of the data is known: R. S.
Sutton, *Learning to Predict by the Methods of Temporal Differences*, Machine Learning 3(1), 9–44,
1988 (not read; unverified). Derived here: the form with a discount and rewards on the transitions,
and the explicit rates and step conditions of items 1 to 3, with their proofs. -/
theorem norm_tdStep_iterate_sub_le (x : ι → S) (r : ι → ℝ) (y : ι → S) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (V₀ : S → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    let Vhat := mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀)
    (∀ c : ℝ, (∀ s, visits x s ≠ 0 → |1 - α * visits x s| + γ * (α * visits x s) ≤ c) →
      ∀ k, ‖(tdStep x r y γ α)^[k] V₀ - Vhat‖ ≤ c ^ k * ‖V₀ - Vhat‖) ∧
    ((∀ s, α * visits x s ≤ 1) → ∀ n : ℕ, (∀ s, visits x s ≠ 0 → n ≤ visits x s) →
      ∀ k, ‖(tdStep x r y γ α)^[k] V₀ - Vhat‖ ≤ (1 - α * n * (1 - γ)) ^ k * ‖V₀ - Vhat‖) ∧
    (0 < α → (∀ s, α * visits x s * (1 + γ) < 2) →
      Tendsto (fun k => (tdStep x r y γ α)^[k] V₀) atTop (𝓝 Vhat)) := by
  intro Vhat
  have hVb : ∀ s, Vhat s = empReward x r γ V₀ s + γ * ∑ s', empKernel x y s s' * Vhat s' :=
    mrpValue_eq (empKernel_mem x y) hγ0 hγ1 _
  have hV0 : ∀ s, visits x s = 0 → Vhat s = V₀ s := fun s hs =>
    value_of_visits_eq_zero x r y hγ0 hγ1 V₀ hs
  clear_value Vhat
  -- the iterates keep the values `V₀` at the unvisited states, where `Vhat = V₀`
  have hfix : ∀ k s, visits x s = 0 → (tdStep x r y γ α)^[k] V₀ s = Vhat s := by
    intro k s hs
    rw [hV0 s hs]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', tdStep, ih]
      rw [visits, card_eq_zero] at hs
      simp [hs]
  have item1 : ∀ c : ℝ, (∀ s, visits x s ≠ 0 → |1 - α * visits x s| + γ * (α * visits x s) ≤ c) →
      ∀ k, ‖(tdStep x r y γ α)^[k] V₀ - Vhat‖ ≤ c ^ k * ‖V₀ - Vhat‖ := by
    intro c hc
    by_cases hv : ∃ s, visits x s ≠ 0
    · obtain ⟨s₀, hs₀⟩ := hv
      have hc0 : 0 ≤ c := le_trans (by positivity) (hc s₀ hs₀)
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ, mul_comm (c ^ k) c, mul_assoc]
        set V := (tdStep x r y γ α)^[k] V₀
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hc0)
        rw [Pi.sub_apply, tdStep_sub x r y γ V₀ Vhat hVb α V s, Real.norm_eq_abs]
        by_cases hs : visits x s = 0
        · simp only [hs, Nat.cast_zero, mul_zero, sub_zero, one_mul]
          rw [visits, card_eq_zero] at hs
          rw [hs, sum_empty, mul_zero, add_zero,
            show V s = Vhat s from hfix k s (by simp [visits, hs]), sub_self, abs_zero]
          exact mul_nonneg hc0 (norm_nonneg _)
        have hle : ∀ z, |V z - Vhat z| ≤ ‖V - Vhat‖ := fun z => by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (V - Vhat) z
        have hsum : |∑ i with x i = s, (V (y i) - Vhat (y i))| ≤ visits x s * ‖V - Vhat‖ := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ _ fun i _ => hle (y i)).trans ?_
          rw [nsmul_eq_mul, visits]
        calc |(1 - α * visits x s) * (V s - Vhat s) +
              α * γ * ∑ i with x i = s, (V (y i) - Vhat (y i))|
            ≤ |1 - α * visits x s| * ‖V - Vhat‖ + α * γ * (visits x s * ‖V - Vhat‖) := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hle s) (abs_nonneg _)
              · rw [abs_mul, abs_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (|1 - α * visits x s| + γ * (α * visits x s)) * ‖V - Vhat‖ := by ring
          _ ≤ c * ‖V - Vhat‖ := mul_le_mul_of_nonneg_right (hc s hs) (norm_nonneg _)
    · push Not at hv
      have h0 : ∀ k, (tdStep x r y γ α)^[k] V₀ - Vhat = 0 := fun k =>
        funext fun s => sub_eq_zero.2 (hfix k s (hv s))
      intro k
      have h00 := h0 0
      rw [Function.iterate_zero, id] at h00
      rw [h0, h00, norm_zero, mul_zero]
  refine ⟨item1, fun h n hn k => item1 _ (fun s hs => ?_) k, fun hα0 h => ?_⟩
  · have hN : (n : ℝ) ≤ visits x s := by exact_mod_cast hn s hs
    rw [abs_of_nonneg (by linarith [h s])]
    nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hN)) (sub_nonneg.2 hγ1.le)]
  · -- a rate `c < 1` for all the visited states
    have hlt : ∀ s, visits x s ≠ 0 → |1 - α * visits x s| + γ * (α * visits x s) < 1 := by
      intro s hs
      have hN : (0 : ℝ) < visits x s := by exact_mod_cast Nat.pos_of_ne_zero hs
      have hαN : 0 < α * visits x s := mul_pos hα0 hN
      rcases le_total (α * visits x s) 1 with h1 | h1
      · rw [abs_of_nonneg (by linarith)]
        nlinarith
      · rw [abs_of_nonpos (by linarith)]
        nlinarith [h s]
    obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
        ∀ s, visits x s ≠ 0 → |1 - α * visits x s| + γ * (α * visits x s) ≤ c := by
      by_cases hT : (univ.filter fun s => visits x s ≠ 0).Nonempty
      · refine ⟨(univ.filter fun s => visits x s ≠ 0).sup' hT
          fun s => |1 - α * visits x s| + γ * (α * visits x s), ?_, ?_, fun s hs => ?_⟩
        · obtain ⟨s, hs⟩ := hT
          exact le_trans (by positivity) (le_sup' _ hs)
        · exact (sup'_lt_iff hT).2 fun s hs => hlt s (mem_filter.1 hs).2
        · exact le_sup' (fun s => |1 - α * visits x s| + γ * (α * visits x s))
            (mem_filter.2 ⟨mem_univ s, hs⟩)
      · refine ⟨0, le_rfl, one_pos, fun s hs => (hT ⟨s, mem_filter.2 ⟨mem_univ s, hs⟩⟩).elim⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
      (item1 c hc) ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖V₀ - Vhat‖

end Cslib.Algorithms.Lean.MarkovDecision.BatchTemporalDifference
