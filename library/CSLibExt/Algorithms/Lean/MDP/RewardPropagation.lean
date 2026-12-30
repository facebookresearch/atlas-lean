/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearFractional
public import MathlibExt.Probability.Distributions.BinomialTail
public import MathlibExt.RingTheory.PowerSeries.LagrangeSolutionCoefficients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# How fast a reward travels back along a corridor

A reward comes only at the end of a long corridor. How many episodes pass before the start learns
about it?

**Setting.** A corridor has $n$ states, numbered by their distance $j \in \{0, \dots, n - 1\}$ from
its end. The corridor is deterministic: every episode starts at distance $n - 1$ and moves one state
closer at each step. The step from distance $0$ ends the episode and earns the only reward, $1$; the
value after the end is $0$. For $n = 0$ there is no state, and an episode changes nothing. Online
TD(λ) with accumulating traces, step $\alpha$, discount $\gamma$ and trace parameter $\lambda$
learns the values, which start at $0$. The tables of values are indexed by all natural numbers, and
the corridor uses the distances $j < n$.

* `jumpTail`: the number $P_k(j)$, from the weights of a sum of $k$ jumps.
* `tdError`, `tdStep`, `tdEpisode`, `replayStep`, `replayEpisode`: the temporal difference, one
  update and one episode of online TD(λ), and one update and one episode of backward replay.
* `tdEpisode_iterate`: after $k$ episodes the state at distance $j$ has the value $\gamma^{j}
  P_k(j)$, where, for $\alpha, \lambda \in [0, 1]$, $P_k(j)$ stands for the probability that $k$
  independent jumps add up to more than $j$, a jump being $0$ with probability $1 - \alpha$ and
  $m \ge 1$ with probability $\alpha (1 - \lambda) \lambda^{m - 1}$; with $\lambda = 1$ a jump is
  $0$ or beyond every state.
* `tdZero_iterate`: with $\lambda = 0$ the value is $\gamma^{j}$ times a binomial tail, for $\alpha
  \in [0, 1]$ the probability of more than $j$ successes in $k$ trials of probability $\alpha$; it
  is $0$ while $k \le j$, so the reward moves back at most one state per episode.
* `tdOne_iterate`: with $\lambda = 1$ (Monte Carlo) the value is $\gamma^{j} (1 - (1 -
  \alpha)^{k})$: the factor $1 - (1 - \alpha)^k$ is the same at every distance, so all states learn
  at the same speed.
* `replayEpisode_iterate`: replaying each episode backwards with TD(0) gives $\gamma^{j}$ times a
  binomial tail, for $\alpha \in [0, 1]$ the probability of more than $j$ successes in $j + k$
  trials; with $\alpha = 1$ the whole corridor is learned in one episode.
* `jumpTail_self`: with $\lambda = \alpha$ the weights of a jump are geometric, and $P_k(j)$ is a
  binomial tail.
* `tdEpisode_iterate_self`: with $\lambda = \alpha$ online TD(λ) gives the values of backward
  replay.

**Reading.** In a corridor of $10$ states with $\alpha = 1/2$ and $\gamma = 1$, after $10$
episodes the start has the value $2^{-10}$ under TD(0), exactly $1/2$ under TD(1/2) and
$1 - 2^{-10}$ under Monte Carlo.

## References

* R. S. Sutton, *Learning to predict by the methods of temporal differences*, Machine Learning 3
  (1988).
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press
  (2018).
* L.-J. Lin, *Self-improving reactive agents based on reinforcement learning, planning and
  teaching*, Machine Learning 8 (1992).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.RewardPropagation

open Finset ProbabilityTheory
open MathlibExt.Probability.GaltonWatson (linearFractionalMass)
open PowerSeries (convolutionPowerCoeff)

/-! ### The jumps of the credit -/

/-- **The tail of a sum of jumps.** For reals $\alpha$ and $\lambda$ and natural numbers $k$ and
$j$, $P_k(j) = 1 - \sum_{s \le j} q_k(s)$, where $q_k$ is the $k$-fold convolution of the weights
$1 - \alpha$ at $0$ and $\alpha (1 - \lambda) \lambda^{m - 1}$ at $m \ge 1$; $q_0$ is $1$ at $0$ and
$0$ elsewhere. For $\alpha, \lambda \in [0, 1]$ it stands for the probability that $k$ independent
jumps add up to more than $j$, a jump being $0$ with probability $1 - \alpha$ and $m \ge 1$ with
probability $\alpha (1 - \lambda) \lambda^{m - 1}$; with $\lambda = 1$ a jump is $0$ or beyond every
state. For other reals $P_k(j)$ is only this formula.

Source: introduced here as notation. -/
noncomputable def jumpTail (α lam : ℝ) (k j : ℕ) : ℝ :=
  1 - ∑ s ∈ range (j + 1), convolutionPowerCoeff (linearFractionalMass (1 - lam) α) k s

/-! ### The corridor and the two ways of learning along it -/

/-- **Temporal difference in the corridor.** The state at a distance $j \ge 1$ from the end of the
corridor moves to the state at distance $j - 1$, and the state at distance $0$ ends the episode with
reward $1$; every other reward is $0$. For a discount $\gamma$ and values $V$, the temporal
difference at distance $0$ is $1 - V(0)$ and at distance $j + 1$ it is $\gamma V(j) - V(j + 1)$.

Source: the temporal difference of R. S. Sutton, *Learning to predict by the methods of
temporal differences*, Machine Learning 3 (1988), with the discount as in R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press (2018); written here for the
corridor. -/
def tdError (γ : ℝ) (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - V 0
  | j + 1 => γ * V j - V (j + 1)

/-- **One online TD(λ) update with accumulating traces.** For a step $\alpha$, a discount
$\gamma$, a trace parameter $\lambda$, values $V$, traces $e$ and the visited distance $d$, the
traces become $e'(j) = \gamma \lambda e(j) + [j = d]$ and the values become
$V(j) + \alpha\, \delta\, e'(j)$, where $\delta$ is the temporal difference of $V$ at $d$.

Source: the online TD(λ) rule of R. S. Sutton, *Learning to predict by the methods of temporal
differences*, Machine Learning 3 (1988), with the discount and the accumulating traces as in R. S.
Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press (2018);
written here for the corridor. -/
def tdStep (α γ lam : ℝ) (p : (ℕ → ℝ) × (ℕ → ℝ)) (d : ℕ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  let e : ℕ → ℝ := fun j => γ * lam * p.2 j + if j = d then 1 else 0
  (fun j => p.1 j + α * tdError γ p.1 d * e j, e)

/-- **One episode of online TD(λ) along a corridor of $n$ states.** Starting from the values $V$ and
zero traces, the updates are applied in the order of the visits, at the distances $n - 1, n - 2,
\dots, 0$ (none for $n = 0$); the episode returns the values.

Source: the online TD(λ) rule of R. S. Sutton, *Learning to predict by the methods of temporal
differences*, Machine Learning 3 (1988), with the discount and the accumulating traces as in R. S.
Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press (2018);
written here for the corridor. -/
def tdEpisode (α γ lam : ℝ) (n : ℕ) (V : ℕ → ℝ) : ℕ → ℝ :=
  ((List.range n).foldl (fun p t => tdStep α γ lam p (n - 1 - t)) (V, fun _ => 0)).1

/-- **One TD(0) update that uses the current values.** For a step $\alpha$, a discount
$\gamma$, values $V$ and a distance $d$, the value at $d$ becomes $V(d) + \alpha\, \delta$, where
$\delta$ is the temporal difference of $V$ at $d$; the other values are unchanged.

Source: the TD(0) rule of R. S. Sutton, *Learning to predict by the methods of temporal
differences*, Machine Learning 3 (1988), written here for the corridor. -/
def replayStep (α γ : ℝ) (V : ℕ → ℝ) (d : ℕ) : ℕ → ℝ :=
  Function.update V d (V d + α * tdError γ V d)

/-- **One episode of the corridor replayed backwards.** Starting from the values $V$, TD(0) updates
are applied at the distances $0, 1, \dots, n - 1$ (none for $n = 0$), from the end of the episode
back to its start, each one with the values left by the previous ones.

Source: the TD(0) rule of R. S. Sutton, *Learning to predict by the methods of temporal
differences*, Machine Learning 3 (1988), written here for the corridor. -/
def replayEpisode (α γ : ℝ) (n : ℕ) (V : ℕ → ℝ) : ℕ → ℝ :=
  (List.range n).foldl (replayStep α γ) V

/-! ### The law of a sum of jumps -/

-- The weights of a jump: `1 - α` at `0` and `α (1 - λ) λ ^ (m - 1)` at `m ≥ 1`.
private noncomputable def jumpLaw (α lam : ℝ) : ℕ → ℝ := linearFractionalMass (1 - lam) α

private lemma jumpLaw_zero (α lam : ℝ) : jumpLaw α lam 0 = 1 - α := rfl

private lemma jumpLaw_succ (α lam : ℝ) (m : ℕ) :
    jumpLaw α lam (m + 1) = α * (1 - lam) * lam ^ m := by
  simp [jumpLaw, linearFractionalMass]

-- The weights of a sum of `k` jumps.
private noncomputable def sumLaw (α lam : ℝ) (k s : ℕ) : ℝ :=
  convolutionPowerCoeff (jumpLaw α lam) k s

private lemma sumLaw_zero (α lam : ℝ) (s : ℕ) :
    sumLaw α lam 0 s = if s = 0 then 1 else 0 := rfl

-- Splitting off one jump.
private lemma sumLaw_succ (α lam : ℝ) (k s : ℕ) :
    sumLaw α lam (k + 1) s = ∑ m ∈ range (s + 1), jumpLaw α lam m * sumLaw α lam k (s - m) := by
  rw [sumLaw, convolutionPowerCoeff, Fin.sum_univ_eq_sum_range
    (fun i => convolutionPowerCoeff (jumpLaw α lam) k i * jumpLaw α lam (s - i)) (s + 1),
    ← sum_range_reflect]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [show s + 1 - 1 - m = s - m by omega, Nat.sub_sub_self hm', mul_comm]
  rfl

private noncomputable def cdf (α lam : ℝ) (k j : ℕ) : ℝ := ∑ s ∈ range (j + 1), sumLaw α lam k s

private noncomputable def window (α lam : ℝ) (k j : ℕ) : ℝ :=
  ∑ d ∈ range (j + 1), lam ^ (j - d) * sumLaw α lam k d

private lemma jumpTail_eq (α lam : ℝ) (k j : ℕ) : jumpTail α lam k j = 1 - cdf α lam k j := rfl

private lemma sumLaw_succ_zero (α lam : ℝ) (k : ℕ) :
    sumLaw α lam (k + 1) 0 = (1 - α) * sumLaw α lam k 0 := by
  rw [sumLaw_succ]
  simp [jumpLaw_zero]

private lemma sumLaw_succ_succ (α lam : ℝ) (k j : ℕ) :
    sumLaw α lam (k + 1) (j + 1) =
      (1 - α) * sumLaw α lam k (j + 1) + α * (1 - lam) * window α lam k j := by
  rw [sumLaw_succ, sum_range_succ']
  simp only [jumpLaw_zero, jumpLaw_succ, Nat.sub_zero]
  have hrefl : ∑ m ∈ range (j + 1), lam ^ m * sumLaw α lam k (j - m) = window α lam k j := by
    rw [window, ← sum_range_reflect]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show j + 1 - 1 - m = j - m by omega, Nat.sub_sub_self hm']
  rw [← hrefl, mul_sum]
  have : ∀ m ∈ range (j + 1), α * (1 - lam) * lam ^ m * sumLaw α lam k (j + 1 - (m + 1)) =
      α * (1 - lam) * (lam ^ m * sumLaw α lam k (j - m)) := fun m _ => by
    rw [show j + 1 - (m + 1) = j - m by omega]; ring
  rw [sum_congr rfl this]
  ring

private lemma window_succ (α lam : ℝ) (k j : ℕ) :
    window α lam k (j + 1) = lam * window α lam k j + sumLaw α lam k (j + 1) := by
  rw [window, sum_range_succ, window, mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd' : d ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hd)
  rw [show j + 1 - d = j - d + 1 by omega, pow_succ]
  ring

/-- The distribution function of a sum of jumps after one more jump. -/
private lemma cdf_succ (α lam : ℝ) (k j : ℕ) :
    cdf α lam (k + 1) j = cdf α lam k j - α * window α lam k j := by
  have hc : ∀ k j, cdf α lam k (j + 1) = cdf α lam k j + sumLaw α lam k (j + 1) := by
    intro k j; simp only [cdf, sum_range_succ (n := j + 1)]
  induction j with
  | zero => simp [cdf, window, sumLaw_succ_zero]; ring
  | succ j ih =>
    rw [hc, hc, ih, sumLaw_succ_succ, window_succ]
    ring

/-- The tail after one more jump: $P_{k+1}(j) = P_k(j) + \alpha W_k(j)$. -/
private lemma jumpTail_succ (α lam : ℝ) (k j : ℕ) :
    jumpTail α lam (k + 1) j = jumpTail α lam k j + α * window α lam k j := by
  rw [jumpTail_eq, jumpTail_eq, cdf_succ]; ring

private lemma jumpTail_zero (α lam : ℝ) (j : ℕ) : jumpTail α lam 0 j = 0 := by
  rw [jumpTail_eq, cdf, sum_eq_single 0 (fun s _ hs => by simp [sumLaw_zero, hs]) (by simp)]
  simp [sumLaw_zero]

private lemma sumLaw_zero_eq (α lam : ℝ) (k : ℕ) : sumLaw α lam k 0 = 1 - jumpTail α lam k 0 := by
  simp [jumpTail_eq, cdf]

private lemma sumLaw_succ_eq (α lam : ℝ) (k j : ℕ) :
    sumLaw α lam k (j + 1) = jumpTail α lam k j - jumpTail α lam k (j + 1) := by
  simp only [jumpTail_eq, cdf, sum_range_succ (n := j + 1)]; ring

/-! ### One episode as one parallel update -/

private lemma foldl_range_succ {β : Type*} (f : β → ℕ → β) (b : β) (t : ℕ) :
    (List.range (t + 1)).foldl f b = f ((List.range t).foldl f b) t := by
  rw [List.range_succ, List.foldl_append]; rfl

/-- After $t \le n$ visits the traces and the values have closed forms. -/
private lemma tdRun_spec (α γ lam : ℝ) (n : ℕ) (V : ℕ → ℝ) :
    ∀ t ≤ n, ∀ j < n,
      ((List.range t).foldl (fun p t => tdStep α γ lam p (n - 1 - t)) (V, fun _ => 0)).2 j =
          (if n - t ≤ j then (γ * lam) ^ (j - (n - t)) else 0) ∧
      ((List.range t).foldl (fun p t => tdStep α γ lam p (n - 1 - t)) (V, fun _ => 0)).1 j =
          V j + α * ∑ d ∈ Ico (n - t) (j + 1), (γ * lam) ^ (j - d) * tdError γ V d := by
  intro t
  induction t with
  | zero =>
    intro _ j hj
    simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
    refine ⟨by simp [show ¬ n ≤ j by omega], ?_⟩
    rw [Ico_eq_empty (by omega)]; simp
  | succ t ih =>
    intro ht j hj
    rw [foldl_range_succ]
    set p := (List.range t).foldl (fun p t => tdStep α γ lam p (n - 1 - t)) (V, fun _ => 0)
      with hp
    have hd : n - 1 - t = n - (t + 1) := by omega
    -- the temporal difference at the visited distance uses the old values
    have hδ : tdError γ p.1 (n - 1 - t) = tdError γ V (n - 1 - t) := by
      have h0 : p.1 (n - 1 - t) = V (n - 1 - t) := by
        rw [(ih (by omega) (n - 1 - t) (by omega)).2, Ico_eq_empty (by omega)]; simp
      rcases Nat.eq_zero_or_pos (n - 1 - t) with hz | hpos
      · rw [hz] at h0 ⊢; simp [tdError, h0]
      · obtain ⟨i, hi⟩ : ∃ i, n - 1 - t = i + 1 := ⟨n - 1 - t - 1, by omega⟩
        have h1 : p.1 i = V i := by
          rw [(ih (by omega) i (by omega)).2, Ico_eq_empty (by omega)]; simp
        rw [hi] at h0 ⊢; simp [tdError, h0, h1]
    have htr : (tdStep α γ lam p (n - 1 - t)).2 j =
        (if n - (t + 1) ≤ j then (γ * lam) ^ (j - (n - (t + 1))) else 0) := by
      simp only [tdStep, (ih (by omega) j hj).1]
      by_cases hj1 : n - t ≤ j
      · simp only [hj1, show ¬ j = n - 1 - t by omega, show n - (t + 1) ≤ j by omega,
          ↓reduceIte, add_zero]
        rw [show j - (n - (t + 1)) = j - (n - t) + 1 by omega, pow_succ]
        ring
      · by_cases hj2 : j = n - 1 - t
        · simp only [hj2, hd, show ¬ n - t ≤ n - (t + 1) by omega, le_refl, ↓reduceIte,
            Nat.sub_self, pow_zero, mul_zero, zero_add]
        · simp only [hj1, hj2, show ¬ n - (t + 1) ≤ j by omega, ↓reduceIte]
          simp
    refine ⟨htr, ?_⟩
    simp only [tdStep] at htr ⊢
    rw [htr, (ih (by omega) j hj).2, hδ, hd]
    by_cases hj1 : n - (t + 1) ≤ j
    · simp only [hj1, ↓reduceIte]
      conv_rhs => rw [sum_eq_sum_Ico_succ_bot (show n - (t + 1) < j + 1 by omega)]
      rw [show n - (t + 1) + 1 = n - t by omega]
      ring
    · simp only [hj1, ↓reduceIte]
      rw [Ico_eq_empty (by omega), Ico_eq_empty (by omega)]; simp

/-- One episode of online TD(λ) equals one parallel update with the old values. -/
private lemma tdEpisode_apply (α γ lam : ℝ) {n j : ℕ} (hj : j < n) (V : ℕ → ℝ) :
    tdEpisode α γ lam n V j =
      V j + α * ∑ d ∈ range (j + 1), (γ * lam) ^ (j - d) * tdError γ V d := by
  rw [tdEpisode, (tdRun_spec α γ lam n V n le_rfl j hj).2, Nat.sub_self, range_eq_Ico]

/-! ### TD(λ) along the corridor -/

/-- **The value of each state after $k$ episodes of online TD(λ).** In a corridor of $n$ states
where only the last transition earns a reward, equal to $1$, run online TD(λ) with accumulating
traces, step $\alpha$, discount $\gamma$ and trace parameter $\lambda$, starting from zero values.
For all reals $\alpha$, $\gamma$ and $\lambda$, every number $k$ of episodes and every distance $j <
n$ from the end of the corridor (the distances of its states), the value of the state at distance
$j$ is $\gamma^{j} P_k(j)$. For $\alpha, \lambda \in [0, 1]$, $P_k(j)$ stands for the probability
that $k$ independent jumps add up to more than $j$, a jump being $0$ with probability $1 - \alpha$
and $m \ge 1$ with probability $\alpha (1 - \lambda) \lambda^{m - 1}$, and with $\lambda = 1$ a jump
is $0$ or beyond every state; for other reals it is only the number $1 - \sum_{s \le j} q_k(s)$,
with $q_k$ the $k$-fold convolution of the weights of a jump.

Source: the online TD(λ) rule of R. S. Sutton, *Learning to predict by the methods of temporal
differences*, Machine Learning 3 (1988). Derived here: the exact values. -/
theorem tdEpisode_iterate (α γ lam : ℝ) {n j : ℕ} (hj : j < n) (k : ℕ) :
    (tdEpisode α γ lam n)^[k] (fun _ => 0) j = γ ^ j * jumpTail α lam k j := by
  induction k generalizing j with
  | zero => simp [jumpTail_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', tdEpisode_apply α γ lam hj, ih hj, jumpTail_succ]
    have hδ : ∀ d ∈ range (j + 1), (γ * lam) ^ (j - d) *
        tdError γ ((tdEpisode α γ lam n)^[k] fun _ => 0) d =
          γ ^ j * (lam ^ (j - d) * sumLaw α lam k d) := by
      intro d hdj
      have hd : d ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hdj)
      have herr : tdError γ ((tdEpisode α γ lam n)^[k] fun _ => 0) d =
          γ ^ d * sumLaw α lam k d := by
        rcases d with _ | i
        · simp only [tdError, ih (by omega : 0 < n), sumLaw_zero_eq]; ring
        · simp only [tdError, ih (by omega : i < n), ih (by omega : i + 1 < n),
            sumLaw_succ_eq]
          ring
      rw [herr, mul_pow, show γ ^ j = γ ^ (j - d) * γ ^ d by
        rw [← pow_add, Nat.sub_add_cancel hd]]
      ring
    rw [sum_congr rfl hδ, ← mul_sum, ← window]
    ring

/-! ### The special cases -/

private lemma binomTail_pascal (N r : ℕ) (α : ℝ) :
    binomTail (N + 1) (r + 1) α = (1 - α) * binomTail N (r + 1) α + α * binomTail N r α := by
  rw [binomTail_succ_trials]
  by_cases h : r ≤ N
  · rw [binomTail_eq_mass_add_of_le h]; ring
  · rw [binomTail_of_lt (by omega : N < r), binomTail_of_lt (by omega : N < r + 1),
      Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- With $\lambda = 0$ the tail is a binomial tail. -/
private lemma jumpTail_zero_lam (α : ℝ) (k j : ℕ) :
    jumpTail α 0 k j = binomTail k (j + 1) α := by
  induction k generalizing j with
  | zero => rw [jumpTail_zero, binomTail_of_lt (by omega)]
  | succ k ih =>
    have hw : window α 0 k j = sumLaw α 0 k j := by
      rw [window, sum_eq_single j (fun d hd hdj => by
        rw [zero_pow (by have := Nat.lt_succ_iff.1 (mem_range.1 hd); omega), zero_mul])
        (by simp)]
      simp
    rw [jumpTail_succ, hw, binomTail_pascal, ih]
    rcases j with _ | i
    · rw [sumLaw_zero_eq, ih, binomTail_zero]; ring
    · rw [sumLaw_succ_eq, ih, ih]; ring

/-- With $\lambda = 1$ every tail $P_k(j)$ is $1 - (1 - \alpha)^k$. -/
private lemma jumpTail_one_lam (α : ℝ) (k j : ℕ) : jumpTail α 1 k j = 1 - (1 - α) ^ k := by
  induction k with
  | zero => simp [jumpTail_zero]
  | succ k ih =>
    have hw : window α 1 k j = 1 - jumpTail α 1 k j := by
      simp [window, jumpTail_eq, cdf]
    rw [jumpTail_succ, hw, ih, pow_succ]; ring

/-- From zero values, a table that obeys the recursion of backward replay is $\gamma^j$ times a
binomial tail. -/
private lemma eq_binomTail_of_rec (α γ : ℝ) (n : ℕ) (u : ℕ → ℕ → ℝ) (h0 : ∀ j < n, u 0 j = 0)
    (h1 : 0 < n → ∀ k, u (k + 1) 0 = (1 - α) * u k 0 + α)
    (h2 : ∀ k j, j + 1 < n → u (k + 1) (j + 1) = (1 - α) * u k (j + 1) + α * γ * u (k + 1) j) :
    ∀ k j, j < n → u k j = γ ^ j * binomTail (j + k) (j + 1) α := by
  intro k
  induction k with
  | zero => intro j hj; rw [h0 j hj, binomTail_of_lt (by omega)]; ring
  | succ k ih =>
    intro j
    induction j with
    | zero =>
      intro hn
      rw [h1 hn, ih 0 hn, show 0 + (k + 1) = k + 1 by omega, binomTail_pascal, binomTail_zero,
        show 0 + k = k by omega]
      ring
    | succ j ihj =>
      intro hj
      rw [h2 k j hj, ih (j + 1) hj, ihj (by omega),
        show j + 1 + (k + 1) = j + k + 1 + 1 by omega, binomTail_pascal,
        show j + 1 + k = j + k + 1 by omega, show j + (k + 1) = j + k + 1 by omega]
      ring

private lemma replayStep_apply (α γ : ℝ) (V : ℕ → ℝ) (d j : ℕ) :
    replayStep α γ V d j = if j = d then V d + α * tdError γ V d else V j := by
  simp [replayStep, Function.update_apply]

/-- After the updates at the distances $0, \dots, t - 1$ the values follow the recursion of
backward replay below $t$ and are unchanged from $t$ on. -/
private lemma replayRun_spec (α γ : ℝ) (V : ℕ → ℝ) : ∀ t,
    (∀ j, t ≤ j → (List.range t).foldl (replayStep α γ) V j = V j) ∧
    (0 < t → (List.range t).foldl (replayStep α γ) V 0 = (1 - α) * V 0 + α) ∧
    (∀ j, j + 1 < t → (List.range t).foldl (replayStep α γ) V (j + 1) =
      (1 - α) * V (j + 1) + α * γ * (List.range t).foldl (replayStep α γ) V j) := by
  intro t
  induction t with
  | zero => exact ⟨fun j _ => rfl, fun h => absurd h (lt_irrefl 0), fun j h => by omega⟩
  | succ t ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [foldl_range_succ, replayStep_apply]
    refine ⟨fun j hj => by simp only [show ¬ j = t by omega, ↓reduceIte, ih1 j (by omega)],
      fun _ => ?_, fun j hj => ?_⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [tdError]; ring
      · simp only [show ¬ (0 = t) by omega, ↓reduceIte, ih2 ht]
    · by_cases hjt : j + 1 = t
      · subst hjt
        simp only [tdError, show ¬ j = j + 1 by omega, ↓reduceIte, ih1 (j + 1) le_rfl]
        ring
      · simp only [hjt, show ¬ j = t by omega, ↓reduceIte, ih3 j (by omega)]

/-- With $\alpha = \lambda$ the tails obey the recursion of backward replay with discount $1$. -/
private lemma jumpTail_self_rec (α : ℝ) (k j : ℕ) :
    jumpTail α α (k + 1) (j + 1) = (1 - α) * jumpTail α α k (j + 1) +
      α * jumpTail α α (k + 1) j := by
  rw [jumpTail_succ, jumpTail_succ, window_succ, sumLaw_succ_eq]; ring

/-- **TD(0) moves the reward back at most one state per episode.** In a corridor of $n$ states where
only the last transition earns a reward, equal to $1$, run online TD(0) with step $\alpha$ and
discount $\gamma$, starting from zero values. For all reals $\alpha$ and $\gamma$, every number $k$
of episodes and every distance $j < n$ from the end of the corridor (the distances of its states),
the state at distance $j$ has the value $\gamma^{j} \sum_{i = j + 1}^{k} \binom{k}{i} \alpha^{i}
(1 - \alpha)^{k - i}$, for $\alpha \in [0, 1]$ $\gamma^j$ times the probability of more than $j$
successes in $k$ independent trials of probability $\alpha$. Hence this value is $0$ whenever $k \le
j$, and with $\alpha = 1$ it is $\gamma^{j}$ whenever $j < k$.

Source: R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT
Press (2018), in substance for the speed of one-step methods. Derived here: the exact values. -/
theorem tdZero_iterate (α γ : ℝ) {n j : ℕ} (hj : j < n) (k : ℕ) :
    (tdEpisode α γ 0 n)^[k] (fun _ => 0) j = γ ^ j * binomTail k (j + 1) α ∧
      (k ≤ j → (tdEpisode α γ 0 n)^[k] (fun _ => 0) j = 0) ∧
      (j < k → (tdEpisode 1 γ 0 n)^[k] (fun _ => 0) j = γ ^ j) := by
  have h : ∀ α, (tdEpisode α γ 0 n)^[k] (fun _ => 0) j = γ ^ j * binomTail k (j + 1) α :=
    fun α => by rw [tdEpisode_iterate α γ 0 hj, jumpTail_zero_lam]
  refine ⟨h α, fun hk => by rw [h, binomTail_of_lt (by omega), mul_zero], fun hk => ?_⟩
  rw [h, binomTail_one_right (by omega), mul_one]

/-- **With $\lambda = 1$ (Monte Carlo), $k$ episodes give every state its return $\gamma^j$ times
the same factor $1 - (1 - \alpha)^k$.** In a corridor of $n$ states where only the last transition
earns a reward, equal to $1$, run online TD(1) with accumulating traces, step $\alpha$ and discount
$\gamma$, starting from zero values. For all reals $\alpha$ and $\gamma$, every number $k$ of
episodes and every distance $j < n$ from the end of the corridor (the distances of its states), the
state at distance $j$ has the value $\gamma^{j} (1 - (1 - \alpha)^{k})$.

Source: R. S. Sutton, *Learning to predict by the methods of temporal differences*, Machine
Learning 3 (1988), for TD(1) as the Monte Carlo rule. Derived here: the exact values. -/
theorem tdOne_iterate (α γ : ℝ) {n j : ℕ} (hj : j < n) (k : ℕ) :
    (tdEpisode α γ 1 n)^[k] (fun _ => 0) j = γ ^ j * (1 - (1 - α) ^ k) := by
  rw [tdEpisode_iterate α γ 1 hj, jumpTail_one_lam]

/-- **Backward replay gives every state $\gamma^j$ times a binomial tail, and with step $\alpha = 1$
one episode gives it its exact value $\gamma^j$.** In a corridor of $n$ states where only the last
transition earns a reward, equal to $1$, replay each episode backwards with TD(0) updates of step
$\alpha$ and discount $\gamma$, from the end of the corridor to its start, starting from zero
values. For all reals $\alpha$ and $\gamma$, every number $k$ of episodes and every distance $j < n$
from the end of the corridor (the distances of its states), the state at distance $j$ has the value
$\gamma^{j} \sum_{i = j + 1}^{j + k} \binom{j + k}{i} \alpha^{i} (1 - \alpha)^{j + k - i}$, and with
$\alpha = 1$ one episode gives it the value $\gamma^{j}$.

Source: L.-J. Lin, *Self-improving reactive agents based on reinforcement learning, planning
and teaching*, Machine Learning 8 (1992), in substance for the speed of backward replay. Derived
here: the exact values. -/
theorem replayEpisode_iterate (α γ : ℝ) {n j : ℕ} (hj : j < n) (k : ℕ) :
    (replayEpisode α γ n)^[k] (fun _ => 0) j = γ ^ j * binomTail (j + k) (j + 1) α ∧
      replayEpisode 1 γ n (fun _ => 0) j = γ ^ j := by
  have key : ∀ α k j, j < n →
      (replayEpisode α γ n)^[k] (fun _ => 0) j = γ ^ j * binomTail (j + k) (j + 1) α :=
    fun α => eq_binomTail_of_rec α γ n (fun k j => (replayEpisode α γ n)^[k] (fun _ => 0) j)
      (fun j _ => rfl)
      (fun hn k => by
        simp only [Function.iterate_succ_apply']
        exact (replayRun_spec α γ _ n).2.1 hn)
      (fun k j hj => by
        simp only [Function.iterate_succ_apply']
        exact (replayRun_spec α γ _ n).2.2 j hj)
  refine ⟨key α k j hj, ?_⟩
  have h1 := key 1 1 j hj
  rw [Function.iterate_one] at h1
  rw [h1, binomTail_one_right le_rfl, mul_one]

/-- **With $\lambda = \alpha$ the weights of a jump are geometric, and the tail of $k$ jumps is a
binomial tail.** For every real $\alpha$ and all natural numbers $k$ and $j$, the tail $P_k(j)$ of a
sum of $k$ jumps with $\lambda = \alpha$, a jump being $0$ with weight $1 - \alpha$ and $m \ge 1$
with weight $(1 - \alpha) \alpha^{m}$, equals $\sum_{i = j + 1}^{j + k} \binom{j + k}{i} \alpha^{i}
(1 - \alpha)^{j + k - i}$.

Source: derived here. -/
theorem jumpTail_self (α : ℝ) (k j : ℕ) : jumpTail α α k j = binomTail (j + k) (j + 1) α := by
  have := eq_binomTail_of_rec α 1 (j + 1) (fun k j => jumpTail α α k j)
    (fun j _ => jumpTail_zero α α j)
    (fun _ k => by
      show jumpTail α α (k + 1) 0 = (1 - α) * jumpTail α α k 0 + α
      rw [jumpTail_succ]; simp [window, sumLaw_zero_eq]; ring)
    (fun k j _ => by
      show jumpTail α α (k + 1) (j + 1) = (1 - α) * jumpTail α α k (j + 1) +
        α * 1 * jumpTail α α (k + 1) j
      rw [jumpTail_self_rec]; ring)
  simpa using this k j (by omega)

/-- **With $\lambda = \alpha$ online TD(λ) gives the values of backward replay.** In a corridor of
$n$ states where only the last transition earns a reward, equal to $1$, start from zero values.
For all reals $\alpha$ and $\gamma$, every number $k$ of episodes and every distance $j < n$ from
the end of the corridor (the distances of its states), online TD(λ) with accumulating traces,
step $\alpha$, discount $\gamma$ and $\lambda = \alpha$ gives the state at distance $j$ the value
that backward replay of the episodes with TD(0) updates of step $\alpha$ and discount $\gamma$
gives it.

Source: derived here. -/
theorem tdEpisode_iterate_self (α γ : ℝ) {n j : ℕ} (hj : j < n) (k : ℕ) :
    (tdEpisode α γ α n)^[k] (fun _ => 0) j = (replayEpisode α γ n)^[k] (fun _ => 0) j := by
  rw [tdEpisode_iterate α γ α hj, jumpTail_self, (replayEpisode_iterate α γ hj k).1]

end Cslib.Algorithms.Lean.RewardPropagation
