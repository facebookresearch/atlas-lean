/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import Mathlib.Topology.UnitInterval

/-!
# Going back one step against starting again

A solution has `H` steps and every step is right with probability `p`; the final answer can be
checked exactly. A solver that only checks at the end starts again after every failure. A solver
that sometimes notices a wrong step erases it and writes it again. How much does noticing help,
and what do false alarms cost?

The model: each written step is right with probability `p`, independently of everything else; a
right step is erased with probability `a`, a false alarm, and a wrong one with probability `d`;
an erased step is written again, with the same probabilities, and a step that is not erased is
kept. When `H` steps are kept, an exact final check accepts the solution if all of them are
right, and otherwise the solver starts again from nothing. The number `T` of written steps until
an accepted solution is the first time at which the Markov chain of these draws (`chain`) reaches
its state of an accepted solution (`solveTime`), and its mean is an extended nonnegative integral
under the law of the chain on paths. A written step is kept with probability
`x = p (1 - a) + (1 - p) (1 - d)` (`keepProb`). For `H = 0` there is nothing to write and
`T = 0`.

* `lintegral_solveTime`: if `p (1 - a) > 0`, the mean of `T` is `H x^(H - 1) / (p (1 - a))^H`.
* `lintegral_solveTime_no_alarm_and_all_errors`: for `p > 0`, without any alarm (`a = d = 0`)
  it is `H / p^H`, exponential in `H` when `p < 1`; when every wrong step and no right one is
  noticed (`a = 0`, `d = 1`) it is `H / p`, linear in `H`.
* `lintegral_solveTime_eq_mul`: for `p > 0` and `a < 1`, alarms multiply the mean without alarms
  by `(1 / (1 - a)) θ^(H - 1)`, where `θ = x / (1 - a) = 1 - (1 - p) (d - a) / (1 - a)`; for
  `p < 1`, `θ < 1` if `d > a`, `θ = 1` if `d = a` and `θ > 1` if `d < a`.

When every wrong step is noticed (`d = 1`), the mean is `H / (p (1 - a))`, linear in `H` whatever
the rate `a < 1` of false alarms; alarms that erase right and wrong steps equally often (`d = a`)
only multiply the mean by `1 / (1 - a)`. For `d ≤ a` the factor `(1 / (1 - a)) θ^(H - 1)` is at
least `1 / (1 - a) ≥ 1` for every `H ≥ 1`, while `θ < 1` for `p < 1` and `d > a`.

## Implementation notes

The states of the chain are the numbers `0, …, 2 H`: `0` is an accepted solution and absorbs;
`n ∈ {1, …, H}` is an attempt with `n - 1` kept steps, all right; `n ∈ {H + 1, …, 2 H}` is an
attempt with `n - H - 1` kept steps, one of them at least wrong. The chain starts at `1`, which is
`0` when `H = 0`. Each transition writes one step.

## Proof outline

* The mean entry time into the state `0` is the only solution of the first-step (Poisson)
  equations that vanishes at `0` (`lintegral_hittingAfter_unique`), once the chain reaches `0`
  almost surely from every state, which holds as every state leads to `0` along kept right steps.
* With `ρ = p (1 - a) / x` and `E = H x^(H - 1) / (p (1 - a))^H`, so that `ρ^H E = H / x`, the
  remaining mean is `(H - k) / x + (1 - ρ^(H - k)) E` after `k` kept right steps and
  `(H - k) / x + E` after `k` kept steps one of which is wrong; these solve the equations, and the
  value at the start is `E`.
* The other two theorems are algebra on this formula.

## References

* S. Yao, D. Yu, J. Zhao, I. Shafran, T. L. Griffiths, Y. Cao and K. Narasimhan,
  *Tree of Thoughts: Deliberate Problem Solving with Large Language Models*, NeurIPS 2023
  (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset unitInterval
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal

namespace Cslib.MachineLearning.VerifiableRewards.GoingBackOneStep

-- The law on paths of the chain of a stochastic matrix `P` started at the state `x`.
local notation "ℙ[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

/-! ### The chain -/

/-- **State after a kept right step.** For $H \ge 0$, the states $0, \dots, 2H$ describe the
attempts at a solution of $H$ steps: $0$ is an accepted solution, $n \in \{1, \dots, H\}$ an attempt
with $n - 1$ kept steps, all right, and $n \in \{H + 1, \dots, 2H\}$ an attempt with $n - H - 1$
kept steps, one of them at least wrong. After a kept right step, the state $n$ becomes $n + 1$ if $n
< H$, $0$ if $n = H$, $n + 1$ if $H < n < 2H$, and $1$ otherwise.

Source: introduced here. -/
def nextRight (H n : ℕ) : ℕ :=
  if n < H then n + 1 else if n = H then 0 else if n < 2 * H then n + 1 else 1

/-- **State after a kept wrong step.** For $H \ge 0$, the states $0, \dots, 2H$ describe the
attempts at a solution of $H$ steps: $0$ is an accepted solution, $n \in \{1, \dots, H\}$ an attempt
with $n - 1$ kept steps, all right, and $n \in \{H + 1, \dots, 2H\}$ an attempt with $n - H - 1$
kept steps, one of them at least wrong. After a kept wrong step, the state $n$ becomes $n + H + 1$
if $n < H$, $1$ if $n = H$, $n + 1$ if $H < n < 2H$, and $1$ otherwise.

Source: introduced here. -/
def nextWrong (H n : ℕ) : ℕ :=
  if n < H then n + H + 1 else if n = H then 1 else if n < 2 * H then n + 1 else 1

/-- **Probability that a written step is kept.** For $p, a, d \in [0, 1]$, $x = p(1 - a) + (1 -
p)(1 - d)$: the probability that a step, right with probability $p$, is kept when a right step is
erased with probability $a$ and a wrong one with probability $d$.

Source: introduced here as notation. -/
def keepProb (p a d : I) : ℝ := p * (1 - a) + (1 - p) * (1 - d)

-- The state after a kept right step lies among the states.
private theorem nextRight_lt {H n : ℕ} (hn : n ≤ 2 * H) :
    nextRight H n < 2 * H + 1 := by
  unfold nextRight
  split_ifs <;> omega

-- From a state other than `0`, the state after a kept wrong step lies among the states.
private theorem nextWrong_lt {H n : ℕ} (h0 : n ≠ 0) (hn : n ≤ 2 * H) :
    nextWrong H n < 2 * H + 1 := by
  unfold nextWrong
  split_ifs <;> omega

-- A sum over the states of a function of the state, restricted to one state given by its number.
private theorem sum_ite_val_eq {M : ℕ} {t : ℕ} (ht : t < M + 1) (f : ℕ → ℝ) :
    ∑ j : Fin (M + 1), (if (j : ℕ) = t then 1 else 0) * f j = f t := by
  rw [Finset.sum_eq_single ⟨t, ht⟩ (fun j _ hj => by
      rw [ite_eq_right fun h => hj (Fin.ext h), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **Markov chain of the written steps.** For $H \ge 0$, the states $0, \dots, 2H$ describe the
attempts at a solution of $H$ steps: $0$ is an accepted solution, $n \in \{1, \dots, H\}$ an attempt
with $n - 1$ kept steps, all right, and $n \in \{H + 1, \dots, 2H\}$ an attempt with $n - H - 1$
kept steps, one of them at least wrong. For $p, a, d \in [0, 1]$, the chain is the stochastic matrix
on these states in which the state $0$ absorbs and, from any other state, a step is right and kept
with probability $p(1 - a)$, which moves to the state after a kept right step, wrong and kept with
probability $(1 - p)(1 - d)$, which moves to the state after a kept wrong step, and erased with
probability $pa + (1 - p)d$, which keeps the state; the probabilities of moves to the same state add
up.

Source: introduced here. -/
noncomputable def chain (H : ℕ) (p a d : I) : StochasticMatrix (2 * H) where
  prob i j :=
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 1 else 0) else
      p * (1 - a) * (if (j : ℕ) = nextRight H i then 1 else 0) +
        (1 - p) * (1 - d) * (if (j : ℕ) = nextWrong H i then 1 else 0) +
          (p * a + (1 - p) * d) * (if j = i then 1 else 0)
  nonneg i j := by
    have := unitInterval.nonneg p
    have := unitInterval.one_sub_nonneg p
    have := unitInterval.nonneg a
    have := unitInterval.one_sub_nonneg a
    have := unitInterval.nonneg d
    have := unitInterval.one_sub_nonneg d
    split_ifs <;> positivity
  row_sum i := by
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ite_true]
      simp
    · simp only [hi, ite_false]
      have hiH : (i : ℕ) ≤ 2 * H := Nat.lt_succ_iff.1 i.2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have h1 := sum_ite_val_eq (nextRight_lt hiH) (fun _ => (1 : ℝ))
      have h2 := sum_ite_val_eq (nextWrong_lt hi hiH) (fun _ => (1 : ℝ))
      simp only [mul_one] at h1 h2
      rw [h1, h2, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      ring

/-- **Number of written steps until an accepted solution.** For a path $\omega(0), \omega(1), \dots$
of states in $\{0, \dots, 2H\}$, the first time $n \ge 0$ with $\omega(n) = 0$, and $\infty$ if
there is none.

Source: introduced here. -/
noncomputable def solveTime {H : ℕ} (ω : ℕ → Fin (2 * H + 1)) : ℕ∞ :=
  hittingAfter (fun n (ω : ℕ → Fin (2 * H + 1)) => ω n) {0} 0 ω

/-! ### The mean number of written steps -/

section Mean

variable {H : ℕ} {p a d : I}

-- One step of the chain from a state other than `0`, against a function of the state.
private theorem sum_prob_mul {i : Fin (2 * H + 1)} (hi : (i : ℕ) ≠ 0) (f : ℕ → ℝ) :
    ∑ j, (chain H p a d).prob i j * f j =
      p * (1 - a) * f (nextRight H i) + (1 - p) * (1 - d) * f (nextWrong H i) +
        (p * a + (1 - p) * d) * f i := by
  have hiH : (i : ℕ) ≤ 2 * H := Nat.lt_succ_iff.1 i.2
  simp only [chain, hi, ite_false, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_ite_val_eq (nextRight_lt hiH), sum_ite_val_eq (nextWrong_lt hi hiH)]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul]

-- The mean `H x^(H - 1) / (p (1 - a))^H` of the number of written steps.
private noncomputable def meanSteps (H : ℕ) (p a d : I) : ℝ :=
  H * keepProb p a d ^ (H - 1) / ((p : ℝ) * (1 - a)) ^ H

-- The mean number of steps still to write from each state:
-- `(H + 1 - n) / x + (1 - ρ^(H + 1 - n)) E` from an attempt with `n - 1` kept steps, all right,
-- where `ρ = p (1 - a) / x` and `E` is the mean from the start; `(2 H + 1 - n) / x + E` from an
-- attempt with a wrong kept step.
private noncomputable def remaining (H : ℕ) (p a d : I) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n ≤ H then
    ((H : ℝ) + 1 - n) / keepProb p a d +
      (1 - ((p : ℝ) * (1 - a) / keepProb p a d) ^ (H + 1 - n)) * meanSteps H p a d
  else ((2 * H : ℝ) + 1 - n) / keepProb p a d + meanSteps H p a d

-- The mean from the start, `ρ^H E = H / x`.
private theorem pow_mul_meanSteps (hx : keepProb p a d ≠ 0) (hr : (p : ℝ) * (1 - a) ≠ 0) :
    ((p : ℝ) * (1 - a) / keepProb p a d) ^ H * meanSteps H p a d = H / keepProb p a d := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [meanSteps]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hH
    simp only [meanSteps, zero_add, Nat.add_sub_cancel]
    set x := keepProb p a d
    set r := (p : ℝ) * (1 - a)
    rw [div_pow]
    field_simp
    ring

-- The remaining mean at the start is the mean of the number of written steps.
private theorem remaining_one (hH : 1 ≤ H) (hx : keepProb p a d ≠ 0)
    (hr : (p : ℝ) * (1 - a) ≠ 0) : remaining H p a d 1 = meanSteps H p a d := by
  have h := pow_mul_meanSteps (H := H) hx hr
  simp only [remaining, one_ne_zero, ite_false, hH, ite_true, Nat.cast_one, Nat.add_sub_cancel]
  rw [sub_mul, one_mul, h]
  ring

-- The remaining means solve the first-step equations away from `0`.
private theorem remaining_eq (hx : keepProb p a d ≠ 0) (hr : (p : ℝ) * (1 - a) ≠ 0)
    {n : ℕ} (hn0 : n ≠ 0) (hn : n ≤ 2 * H) :
    remaining H p a d n = 1 + (p * (1 - a) * remaining H p a d (nextRight H n) +
      (1 - p) * (1 - d) * remaining H p a d (nextWrong H n) +
        (p * a + (1 - p) * d) * remaining H p a d n) := by
  have hxdef : keepProb p a d = p * (1 - a) + (1 - p) * (1 - d) := rfl
  set E := meanSteps H p a d
  rcases lt_trichotomy n H with hlt | heq | hgt
  · -- an attempt with all its kept steps right, not the last one
    have hR : nextRight H n = n + 1 := by simp [nextRight, hlt]
    have hW : nextWrong H n = n + H + 1 := by simp [nextWrong, hlt]
    have hk : H + 1 - n = (H - n) + 1 := by omega
    have hk' : H + 1 - (n + 1) = H - n := by omega
    simp only [remaining, hR, hW, hn0, ite_false, hlt.le, ite_true, Nat.succ_ne_zero,
      show n + 1 ≤ H from hlt, show ¬ n + H + 1 ≤ H by omega, hk, hk', pow_succ]
    push_cast
    simp only [keepProb] at hx ⊢
    field_simp
    ring
  · -- the last step of an attempt with all its kept steps right
    subst heq
    have hH : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hR : nextRight n n = 0 := by simp [nextRight]
    have hW : nextWrong n n = 1 := by simp [nextWrong]
    rw [hR, hW, remaining_one hH hx hr]
    simp only [remaining, hn0, ite_false, le_rfl, ite_true, show n + 1 - n = 1 by omega, pow_one]
    simp only [keepProb] at hx ⊢
    field_simp
    ring
  · -- an attempt with a wrong kept step
    have hH : 1 ≤ H := by omega
    by_cases hlt2 : n < 2 * H
    · have hR : nextRight H n = n + 1 := by
        simp [nextRight, show ¬ n < H by omega, show n ≠ H by omega, hlt2]
      have hW : nextWrong H n = n + 1 := by
        simp [nextWrong, show ¬ n < H by omega, show n ≠ H by omega, hlt2]
      simp only [remaining, hR, hW, hn0, ite_false, Nat.succ_ne_zero, show ¬ n ≤ H by omega,
        show ¬ n + 1 ≤ H by omega]
      push_cast
      simp only [keepProb] at hx ⊢
      field_simp
      ring
    · have hn2 : n = 2 * H := by omega
      have hR : nextRight H n = 1 := by
        simp [nextRight, show ¬ n < H by omega, show n ≠ H by omega, hlt2]
      have hW : nextWrong H n = 1 := by
        simp [nextWrong, show ¬ n < H by omega, show n ≠ H by omega, hlt2]
      rw [hR, hW, remaining_one hH hx hr]
      subst hn2
      simp only [remaining, hn0, ite_false, show ¬ 2 * H ≤ H by omega]
      push_cast
      simp only [keepProb] at hx ⊢
      field_simp
      ring

end Mean

/-! ### Every state leads to a right solution -/

section Reach

variable {H : ℕ} {p a d : I}

-- From a state other than `0`, the chain moves to the state after a kept right step with
-- probability at least `p (1 - a)`.
private theorem le_prob_nextRight {i : Fin (2 * H + 1)} (hi : (i : ℕ) ≠ 0) :
    (p : ℝ) * (1 - a) ≤ (chain H p a d).prob i
      ⟨nextRight H i, nextRight_lt (Nat.lt_succ_iff.1 i.2)⟩ := by
  have := unitInterval.nonneg p
  have := unitInterval.one_sub_nonneg p
  have := unitInterval.nonneg a
  have := unitInterval.one_sub_nonneg d
  have := unitInterval.nonneg d
  simp only [chain, hi, ite_false, ite_true]
  have h1 : 0 ≤ (1 - (p : ℝ)) * (1 - d) * (if nextRight H i = nextWrong H i then 1 else 0) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ ((p : ℝ) * a + (1 - p) * d) *
      (if (⟨nextRight H i, nextRight_lt (Nat.lt_succ_iff.1 i.2)⟩ : Fin (2 * H + 1)) = i
        then 1 else 0) := by
    split_ifs <;> positivity
  linarith

-- A state that moves with positive probability to a state from which the chain reaches `0` in
-- some number of steps reaches `0` itself.
private theorem reach_of_prob_pos {P : StochasticMatrix (2 * H)} {x y : Fin (2 * H + 1)}
    (hxy : 0 < P.prob x y) (hy : ∃ n, 0 < P.matPow n y 0) : ∃ n, 0 < P.matPow n x 0 := by
  obtain ⟨n, hn⟩ := hy
  refine ⟨n + 1, ?_⟩
  change 0 < ∑ k, P.prob x k * P.matPow n k 0
  exact (mul_pos hxy hn).trans_le (Finset.single_le_sum (f := fun k => P.prob x k * P.matPow n k 0)
    (fun k _ => mul_nonneg (P.nonneg x k) (StochasticMatrix.matPow_nonneg P n k 0))
    (Finset.mem_univ y))

-- Every state reaches the state `0` with positive probability in some number of steps.
private theorem reach (hr : 0 < (p : ℝ) * (1 - a)) (y : Fin (2 * H + 1)) :
    ∃ n, 0 < (chain H p a d).matPow n y 0 := by
  set P := chain H p a d
  have hstep : ∀ (n : ℕ) (hn : n < 2 * H + 1), n ≠ 0 →
      (∃ k, 0 < P.matPow k ⟨nextRight H n, nextRight_lt (Nat.lt_succ_iff.1 hn)⟩ 0) →
        ∃ k, 0 < P.matPow k ⟨n, hn⟩ 0 := fun n hn hn0 h =>
    reach_of_prob_pos (hr.trans_le (le_prob_nextRight (i := ⟨n, hn⟩) hn0)) h
  have h0 : ∃ k, 0 < P.matPow k 0 0 := ⟨0, by simp [StochasticMatrix.matPow]⟩
  -- the states of attempts with all their kept steps right
  have hgood : ∀ m n (hn : n < 2 * H + 1), n ≠ 0 → n ≤ H → H - n = m →
      ∃ k, 0 < P.matPow k ⟨n, hn⟩ 0 := by
    intro m
    induction m with
    | zero =>
      intro n hn hn0 hnH hm
      refine hstep n hn hn0 ?_
      have hR : nextRight H n = 0 := by simp [nextRight, show n = H by omega]
      simp only [hR]
      exact h0
    | succ m ih =>
      intro n hn hn0 hnH hm
      refine hstep n hn hn0 ?_
      have hR : nextRight H n = n + 1 := by simp [nextRight, show n < H by omega]
      simp only [hR]
      exact ih (n + 1) (by omega) (by omega) (by omega) (by omega)
  -- the states of attempts with a wrong kept step
  have hbad : ∀ m n (hn : n < 2 * H + 1), H < n → 2 * H - n = m →
      ∃ k, 0 < P.matPow k ⟨n, hn⟩ 0 := by
    intro m
    induction m with
    | zero =>
      intro n hn hHn hm
      refine hstep n hn (by omega) ?_
      have hR : nextRight H n = 1 := by
        simp [nextRight, show ¬ n < H by omega, show n ≠ H by omega, show ¬ n < 2 * H by omega]
      simp only [hR]
      exact hgood _ 1 (by omega) one_ne_zero (by omega) rfl
    | succ m ih =>
      intro n hn hHn hm
      refine hstep n hn (by omega) ?_
      have hR : nextRight H n = n + 1 := by
        simp [nextRight, show ¬ n < H by omega, show n ≠ H by omega, show n < 2 * H by omega]
      simp only [hR]
      exact ih (n + 1) (by omega) (by omega) (by omega)
  obtain ⟨n, hn⟩ := y
  by_cases hn0 : n = 0
  · subst hn0
    exact h0
  · by_cases hnH : n ≤ H
    · exact hgood _ n hn hn0 hnH rfl
    · exact hbad _ n hn (by omega) rfl

end Reach

/-- **If each written step is right with probability $p$ and a right step is erased with probability
$a$, with $p(1 - a) > 0$, a solver that writes $H$ steps, erases a step it notices to be wrong and
starts again when the final check fails writes $H x^{H-1}/(p(1 - a))^H$ steps on average until a
right solution, with $x$ the probability that a step is kept.** A solver writes the $H$ steps of a
solution one at a time. Each written step is right with probability $p$, independently of everything
else; a right step is erased with probability $a$, a false alarm, and a wrong one with probability
$d$, independently; an erased step is written again with the same probabilities, and a step that is
not erased is kept. When $H$ steps are kept, an exact final check accepts the solution if all of
them are right; otherwise the solver erases everything and starts again. These draws make a Markov
chain whose state records the number of kept steps of the current attempt and whether they are all
right, with one more state for an accepted solution; each transition writes one step. Let $T$ be the
first time at which the chain, started from an attempt with no kept step, is at an accepted
solution: the number of written steps until an accepted solution. For $H = 0$ there is nothing to
write and $T = 0$. Let $x = p(1 - a) + (1 - p)(1 - d)$ be the probability that a written step is
kept, and let $\mathbb{E}[T]$ be the mean of $T$, an extended nonnegative integral under the law of
the chain on paths. If $p(1 - a) > 0$, then

$$\mathbb{E}[T] = \frac{H x^{H-1}}{(p(1 - a))^H},$$

which is $0$ for $H = 0$.

Source: derived here. Deliberate problem solving by language models, with partial solutions that are
evaluated and abandoned, is the subject of S. Yao, D. Yu, J. Zhao, I. Shafran, T. L. Griffiths, Y.
Cao and K. Narasimhan, *Tree of Thoughts: Deliberate Problem Solving with Large Language Models*,
NeurIPS 2023 (not read; unverified). -/
theorem lintegral_solveTime (H : ℕ) (p a d : I) (hr : 0 < (p : ℝ) * (1 - a)) :
    ∫⁻ ω, ENat.toENNReal (solveTime ω)
        ∂markovChainMeasure (finiteChainKernel (chain H p a d)) (Measure.dirac 1) =
      ENNReal.ofReal (H * keepProb p a d ^ (H - 1) / ((p : ℝ) * (1 - a)) ^ H) := by
  set P := chain H p a d
  have hx : keepProb p a d ≠ 0 := by
    have := unitInterval.one_sub_nonneg p
    have := unitInterval.one_sub_nonneg d
    have : 0 ≤ (1 - (p : ℝ)) * (1 - d) := by positivity
    exact (hr.trans_le (le_add_of_nonneg_right this)).ne'
  -- the chain reaches the state `0` almost surely
  have hA : ∀ y ∉ ({0} : Set (Fin (2 * H + 1))),
      0 < ℙ[P, y] {ω | hittingAfter (fun n (ω : ℕ → Fin (2 * H + 1)) => ω n) {0} 0 ω < ⊤} := by
    intro y _
    obtain ⟨n, hn⟩ := reach hr y
    have hpos : 0 < ℙ[P, y] {ω | ω n = 0} := by
      have := measureReal_eval_eq_matPow P n y 0
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, ENNReal.toReal_zero] at this
      exact hn.ne this
    refine hpos.trans_le (measure_mono fun ω hω => ?_)
    exact (hittingAfter_coord_lt_top_iff _ ω).2 ⟨n, hω⟩
  have hT := ae_hittingAfter_lt_top P {0} hA
  obtain ⟨hfin, -, -, huniq⟩ := lintegral_hittingAfter_unique P {0} hT
  -- the remaining means solve the Poisson problem
  have hu := huniq (fun y => remaining H p a d y) (fun y hy => by
      have hy0 : (y : ℕ) ≠ 0 := fun h => hy (Fin.ext h)
      have := remaining_eq (d := d) hx hr.ne' hy0 (Nat.lt_succ_iff.1 y.2)
      rw [sum_prob_mul hy0]
      exact this)
    (fun y hy => by
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp [remaining])
  have h1 := congrFun hu 1
  simp only [solveTime]
  rw [← ENNReal.ofReal_toReal (hfin 1).ne, ← h1]
  congr 1
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [remaining]
  · have hval : ((1 : Fin (2 * H + 1)) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]
    rw [hval, remaining_one hH hx hr.ne']
    rfl

/-- **If each written step is right with probability $p > 0$, a solver that writes $H$ steps and
starts again when the final check fails writes $H/p^H$ steps on average without any alarm, and $H/p$
when every wrong step and no right one is noticed and erased.** A solver writes the $H$ steps of a
solution one at a time. Each written step is right with probability $p$, independently of everything
else; a right step is erased with probability $a$, a false alarm, and a wrong one with probability
$d$, independently; an erased step is written again with the same probabilities, and a step that is
not erased is kept. When $H$ steps are kept, an exact final check accepts the solution if all of
them are right; otherwise the solver erases everything and starts again. These draws make a Markov
chain whose state records the number of kept steps of the current attempt and whether they are all
right, with one more state for an accepted solution; each transition writes one step. Let $T$ be the
first time at which the chain, started from an attempt with no kept step, is at an accepted
solution: the number of written steps until an accepted solution. For $H = 0$ there is nothing to
write and $T = 0$. Let $x = p(1 - a) + (1 - p)(1 - d)$ be the probability that a written step is
kept, and let $\mathbb{E}[T]$ be the mean of $T$, an extended nonnegative integral under the law of
the chain on paths. Let $p > 0$. Then:

1. without any alarm, $a = d = 0$, $\mathbb{E}[T] = H/p^H$;
2. when every wrong step and no right one is erased, $a = 0$ and $d = 1$, $\mathbb{E}[T] = H/p$.

Source: derived here. -/
theorem lintegral_solveTime_no_alarm_and_all_errors (H : ℕ) (p : I) (hp : 0 < (p : ℝ)) :
    ∫⁻ ω, ENat.toENNReal (solveTime ω)
        ∂markovChainMeasure (finiteChainKernel (chain H p 0 0)) (Measure.dirac 1) =
      ENNReal.ofReal (H / (p : ℝ) ^ H) ∧
    ∫⁻ ω, ENat.toENNReal (solveTime ω)
        ∂markovChainMeasure (finiteChainKernel (chain H p 0 1)) (Measure.dirac 1) =
      ENNReal.ofReal (H / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  refine ⟨?_, ?_⟩
  · rw [lintegral_solveTime H p 0 0 (by simpa using hp)]
    congr 1
    simp [keepProb]
  · rw [lintegral_solveTime H p 0 1 (by simpa using hp)]
    congr 1
    simp only [keepProb, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, mul_one, sub_self,
      mul_zero, add_zero]
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hH
      simp only [zero_add, Nat.add_sub_cancel]
      field_simp
      ring

/-- **If each written step is right with probability $p > 0$, and a right step and a wrong step are
erased with probabilities $a < 1$ and $d$, the average number of written steps of a solver of $H$
steps that starts again when the final check fails is $\theta^{H-1}/(1 - a)$ times the average
without alarms, with $\theta = 1 - (1 - p)(d - a)/(1 - a)$; when $p < 1$, $\theta$ is below one if
wrong steps are erased more often than right ones, equal to one if as often, and above one if less
often.** A solver writes the $H$ steps of a solution one at a time. Each written step is right with
probability $p$, independently of everything else; a right step is erased with probability $a$, a
false alarm, and a wrong one with probability $d$, independently; an erased step is written again
with the same probabilities, and a step that is not erased is kept. When $H$ steps are kept, an
exact final check accepts the solution if all of them are right; otherwise the solver erases
everything and starts again. These draws make a Markov chain whose state records the number of kept
steps of the current attempt and whether they are all right, with one more state for an accepted
solution; each transition writes one step. Let $T$ be the first time at which the chain, started
from an attempt with no kept step, is at an accepted solution: the number of written steps until an
accepted solution. For $H = 0$ there is nothing to write and $T = 0$. Let $x = p(1 - a) + (1 -
p)(1 - d)$ be the probability that a written step is kept, and let $\mathbb{E}[T]$ be the mean of
$T$, an extended nonnegative integral under the law of the chain on paths. Write
$\mathbb{E}_{a,d}[T]$ for the mean with the probabilities $a$ and $d$ of erasing a right and a wrong
step, the probability $p$ being fixed, and let $\theta = 1 - (1 - p)(d - a)/(1 - a)$. Let $p > 0$
and $a < 1$. Then:

1. $\mathbb{E}_{a,d}[T] = \frac{1}{1 - a}\,\theta^{H-1}\,\mathbb{E}_{0,0}[T]$;
2. $x/(1 - a) = \theta$;
3. if $p < 1$ and $a < d$, then $\theta < 1$;
4. if $d = a$, then $\theta = 1$;
5. if $p < 1$ and $d < a$, then $\theta > 1$.

Source: derived here. -/
theorem lintegral_solveTime_eq_mul (H : ℕ) (p a d : I) (hp : 0 < (p : ℝ)) (ha : (a : ℝ) < 1) :
    ∫⁻ ω, ENat.toENNReal (solveTime ω)
        ∂markovChainMeasure (finiteChainKernel (chain H p a d)) (Measure.dirac 1) =
      ENNReal.ofReal (1 / (1 - a) * (1 - (1 - p) * (d - a) / (1 - a) : ℝ) ^ (H - 1)) *
        ∫⁻ ω, ENat.toENNReal (solveTime ω)
          ∂markovChainMeasure (finiteChainKernel (chain H p 0 0)) (Measure.dirac 1) ∧
    keepProb p a d / (1 - a) = 1 - (1 - p) * (d - a) / (1 - a) ∧
    ((p : ℝ) < 1 → (a : ℝ) < d → (1 - (1 - p) * (d - a) / (1 - a) : ℝ) < 1) ∧
    ((d : ℝ) = a → (1 - (1 - p) * (d - a) / (1 - a) : ℝ) = 1) ∧
    ((p : ℝ) < 1 → (d : ℝ) < a → 1 < (1 - (1 - p) * (d - a) / (1 - a) : ℝ)) := by
  have h1a : (0 : ℝ) < 1 - a := sub_pos.2 ha
  have hr : 0 < (p : ℝ) * (1 - a) := mul_pos hp h1a
  have hθ : keepProb p a d / (1 - a) = 1 - (1 - p) * (d - a) / (1 - a) := by
    unfold keepProb
    field_simp
    ring
  have hx0 : 0 ≤ keepProb p a d := by
    have := unitInterval.one_sub_nonneg p
    have := unitInterval.one_sub_nonneg d
    unfold keepProb
    positivity
  refine ⟨?_, hθ, fun hp1 had => ?_, fun hda => by rw [hda]; simp, fun hp1 hda => ?_⟩
  · rw [lintegral_solveTime H p a d hr, lintegral_solveTime H p 0 0 (by simpa using hp),
      ← ENNReal.ofReal_mul (by rw [← hθ]; positivity)]
    congr 1
    have hE00 : (H : ℝ) * keepProb p 0 0 ^ (H - 1) / ((p : ℝ) * (1 - ((0 : I) : ℝ))) ^ H =
        H / (p : ℝ) ^ H := by
      simp [keepProb]
    rw [hE00, ← hθ]
    set x := keepProb p a d
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hH
      simp only [zero_add, Nat.add_sub_cancel]
      rw [div_pow, mul_pow]
      field_simp
      ring
  · have : 0 < (1 - (p : ℝ)) * (d - a) / (1 - a) :=
      div_pos (mul_pos (sub_pos.2 hp1) (sub_pos.2 had)) h1a
    linarith
  · have : (1 - (p : ℝ)) * (d - a) / (1 - a) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hp1) (sub_neg.2 hda)) h1a
    linarith

end Cslib.MachineLearning.VerifiableRewards.GoingBackOneStep
