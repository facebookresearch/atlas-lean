/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Tactic

/-!
# Multiplicative weights with unknown horizon

Play starts with one round in the first epoch. Each subsequent epoch has twice as many scheduled
rounds and starts afresh; the fixed-rate learner in the last epoch runs only on the observed prefix.
-/

@[expose] public section

namespace Cslib.MachineLearning.DyadicHedge

open Finset Real Hedge

variable {n : ℕ}

/-- **Observed part of a scheduled doubling epoch.**
Number rounds from one and epochs from zero. Epoch $j$ starts at round $2^j$ and has capacity
$2^j$. From a finite loss history, take exactly the entries belonging to that epoch, stopping
at the last observed entry if it comes earlier. The list is empty if the epoch has not begun.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.5, p. 331, asks for a rate schedule changing on powers of two.
This prefix-compatible representation by finite lists is defined here. -/
def epoch {α : Type*} (j : ℕ) (ls : List α) : List α :=
  (ls.drop (2 ^ j - 1)).take (2 ^ j)

/-- **Cumulative loss of a horizon-free multiplicative-weights schedule.**
For $n$ actions with loss vectors in $[0,1]^n$, restart with unit weights at each round $2^j$.
Within that epoch use learning rate $\sqrt{8\ln(n)/2^j}$ and multiply each weight by the
exponential of minus the rate times the observed loss. Before the update the prediction law
is proportional to the weights. Sum its expected losses on the rounds actually played; the
rate does not depend on the final round. With one action the rate is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.5, p. 331, asks for an unknown-horizon guarantee by changing
the rate at dyadic times. This unit-weight restart schedule and its truncated final epoch
are specified here. -/
noncomputable def loss (ls : List (Fin n → ℝ)) :=
  ∑ j ∈ range (ls.length.log2 + 1),
    algLoss (√(8 * log n / (2 : ℝ)^j)) (epoch j ls) (fun _ => 1)

private theorem epoch_cover (i : Fin n) (ls : List (Fin n → ℝ)) (k : ℕ) :
    ∑ j ∈ range k, expertLoss i (epoch j ls) = expertLoss i (ls.take (2^k - 1)) := by
  induction k with
  | zero => simp [expertLoss]
  | succ k ih =>
    rw [sum_range_succ, ih, show 2^(k+1)-1 = (2^k-1)+2^k by
      have hp : 0 < 2^k := by positivity
      rw [pow_succ]; omega, List.take_add]; simp [epoch, expertLoss]

private theorem cover_horizon (i : Fin n) (ls : List (Fin n → ℝ)) (ht : 0 < ls.length) :
    ∑ j ∈ range (ls.length.log2 + 1), expertLoss i (epoch j ls) = expertLoss i ls := by
  rw [epoch_cover, List.take_of_length_le]
  have h : ls.length < 2^(ls.length.log2 + 1) := (Nat.log2_lt ht.ne').mp (by omega)
  omega

private theorem one_epoch (i : Fin n) (ls : List (Fin n → ℝ)) (hb : Bounded ls) (j : ℕ) :
    algLoss (√(8 * log n / (2 : ℝ)^j)) (epoch j ls) (fun _ => 1) - expertLoss i (epoch j ls) ≤
      √((2 : ℝ)^j * log n / 2) := by
  have hp : (0 : ℝ) < 2^j := by positivity
  by_cases hn : 1 < n
  · have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
    have hη : 0 < √(8 * log n / (2 : ℝ)^j) := sqrt_pos.mpr (by positivity)
    have cut : Bounded (epoch j ls) := fun l hl =>
      hb l (List.mem_of_mem_drop (List.mem_of_mem_take hl))
    have h := regret_le_hoeffding hη _ cut i
    have len : ((epoch j ls).length : ℝ) ≤ (2 : ℝ)^j := by
      exact_mod_cast (List.length_take_le (2^j) (ls.drop (2^j-1)))
    have opt := hoeffdingBound_tuned hp hlog
    unfold hoeffdingBound at opt
    nlinarith [mul_le_mul_of_nonneg_left len hη.le]
  · have hn1 : n = 1 := by have := Fin.pos i; omega
    have eqs (u v : Fin n) : u = v := by apply Fin.ext; omega
    rw [algLoss_eq_expertLoss_of_const _ _ (fun _ => one_pos) (fun _ _ u v => congrArg _ (eqs u v)),
      sub_self, hn1]; simp

private theorem root_power (k : ℕ) : √((2:ℝ)^k) = (√2)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, sqrt_mul (by positivity), ih, pow_succ]

/-- **A single doubling schedule satisfies the unknown-horizon regret bound.**
For each positive number of actions $n$, fix any finite list of $T$ loss vectors with
entries between zero and one. At the start of epoch $j$, reset all weights to one and set
the exponential update rate to $\sqrt{8\ln(n)/2^j}$. That epoch is scheduled to run from
round $2^j$ through round $2^{j+1}-1$, regardless of when observation stops. Its prediction
is the normalized weight vector. The total expected loss minus the cumulative loss of any
fixed action is at most $\frac{\sqrt 2}{\sqrt 2-1}\sqrt{T\ln(n)/2}$. At $T=0$ and at
$n=1$ this bound is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.5, p. 331, asks for a varying-rate multiplicative-weights
guarantee with the displayed geometric factor. The explicit restarted implementation, the
natural-logarithm bound for partial last epochs, and the boundary cases are proved here. -/
theorem regret_bound (ls : List (Fin n → ℝ)) (hb : Bounded ls) (i : Fin n) :
    loss ls - expertLoss i ls ≤ √2 / (√2 - 1) * √((ls.length : ℝ) * log n / 2) := by
  cases ls with
  | nil => simp [loss, epoch, algLoss, expertLoss]
  | cons l ls =>
    let t := (l :: ls).length
    let k := t.log2
    have ht : 0 < t := by dsimp [t]; simp
    have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast (Fin.pos i))
    have q : 1 < √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]
    have b := sum_le_sum (s := range (k+1)) fun j _ => one_epoch i (l :: ls) hb j
    rw [sum_sub_distrib, cover_horizon i (l :: ls) ht] at b
    change loss (l :: ls) - expertLoss i (l :: ls) ≤ _ at b
    have B (j : ℕ) : √((2:ℝ)^j * log n / 2) = (√2)^j * √(log n / 2) := by
      rw [mul_div_assoc, sqrt_mul (by positivity), root_power]
    simp_rw [B] at b; rw [← sum_mul] at b
    have le : (√2)^k ≤ √(t : ℝ) := by
      rw [← root_power]; apply sqrt_le_sqrt; exact_mod_cast Nat.log2_self_le ht.ne'
    have geo := geom_sum_mul (√2) (k+1)
    have G : (∑ j ∈ range (k+1), (√2)^j) ≤ √2 / (√2-1) * √(t:ℝ) := by
      rw [div_mul_eq_mul_div]; apply (le_div_iff₀ (sub_pos.mpr q)).2
      rw [geo, pow_succ]; nlinarith [mul_le_mul_of_nonneg_right le (sqrt_nonneg 2)]
    calc _ ≤ _ := b
         _ ≤ (√2 / (√2-1) * √(t:ℝ)) * √(log n/2) :=
            mul_le_mul_of_nonneg_right G (sqrt_nonneg _)
         _ = _ := by rw [mul_assoc, ← sqrt_mul (by positivity), ← mul_div_assoc]

end Cslib.MachineLearning.DyadicHedge
