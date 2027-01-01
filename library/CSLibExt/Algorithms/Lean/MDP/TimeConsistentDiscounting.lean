/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.TFAE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# If preferences between delayed rewards never change with time, discounting is geometric

Reinforcement learning weighs a reward received after a delay $t$ by $\gamma^t$. With another
positive weight $d(t)$, an agent that compares delayed rewards can change its mind while it waits:
a plan that it prefers at time $0$ is no longer preferred at time $1$. This file shows that the
comparisons never change with time exactly when the weights are geometric, $d(t) = d(0) \gamma^t$,
and that every other choice of weights gives a strict reversal.

## Results

* `time_consistent_tfae`: for positive weights $d$, four conditions are equivalent. Waiting one
  step never changes the comparison of two delayed rewards; the weights are geometric; waiting one
  step never changes the comparison of two plans of finite length; and the value of every plan
  satisfies the recursion $V_0 = d(0) r_0 + \gamma V_1$ with one constant $\gamma$, the Bellman
  recursion of dynamic programming.
* `exists_preference_reversal`: for positive weights that are not geometric there are two rewards
  $x$ and $y > 0$ and two delays such that, seen from time $0$, the reward $y$ is strictly preferred
  and, seen from time $1$, the reward $x$ is. Which of the two comes first depends on the weights.
  For the hyperbolic weights $d(t) = 1 / (1 + t)$, the reward $1$ after one step against $8/5$ after
  two steps: the later reward is preferred from time $0$, and the earlier one from time $1$.

## Implementation notes

The weights are a function `d : ℕ → ℝ` with `0 < d t` for every `t`. A reward `x` after a delay
`s` is worth `d s * x`; a plan is a sequence `u : ℕ → ℝ` of rewards, and its value over a horizon
`N` is `∑ k ∈ range N, d k * u k`. One step later, the reward of the plan at time `k + 1` has the
delay `k`, so the value of the plan from time `1` is `∑ k ∈ range N, d k * u (k + 1)`.

Proof ideas. Two rewards of equal value stay of equal value one step later, so all the ratios
$d(t + 1) / d(t)$ are equal to $d(1) / d(0)$. Conversely, for geometric weights the values one step
later are the values multiplied by $\gamma$. If two ratios differ, $d(a + 1) / d(a) <
d(b + 1) / d(b)$, a ratio $x / y$ strictly between $d(b) / d(a)$ and $d(b + 1) / d(a + 1)$ gives
the reversal.

## References

* R. H. Strotz, *Myopia and Inconsistency in Dynamic Utility Maximization*, Review of Economic
  Studies 23, 1955 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TimeConsistentDiscounting

open Finset

/-! ### Two lemmas -/

-- A sum against a sequence with one nonzero entry, at a time inside the range.
private lemma sum_mul_single (f : ℕ → ℝ) {s N : ℕ} (hs : s < N) (x : ℝ) :
    ∑ k ∈ range N, f k * (if k = s then x else 0) = f s * x := by
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq' (range N) s (fun k => f k * x)]
  simp [mem_range.2 hs]

-- Weights whose ratios `d (t + 1) / d t` all equal `d 1 / d 0` are geometric.
private lemma geometric_of_ratio {d : ℕ → ℝ} (hd : ∀ t, 0 < d t)
    (h : ∀ t, d (t + 1) * d 0 = d 1 * d t) : ∃ γ, 0 < γ ∧ ∀ t, d t = d 0 * γ ^ t := by
  have h0 := hd 0
  refine ⟨d 1 / d 0, div_pos (hd 1) h0, fun t => ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have e : d (t + 1) = d 1 / d 0 * d t := by
      field_simp
      linarith [h t]
    rw [e, ih, pow_succ]
    ring

/-! ### The characterization -/

/-- **Preferences that never change with time, and geometric discounting.** Let
$d(0), d(1), d(2), \dots$ be positive real numbers, the weights of rewards received after the
delays $0, 1, 2, \dots$: a reward $x$ after the delay $s$ is worth $d(s) x$. The following are
equivalent:

1. for all delays $s$ and $t$ and all rewards $x, y > 0$, $d(t) y \le d(s) x$ if and only if
   $d(t + 1) y \le d(s + 1) x$: waiting one step does not change the comparison of the two
   rewards;
2. there is $\gamma > 0$ with $d(t) = d(0) \gamma^t$ for every $t$;
3. for every horizon $N$ and all real sequences $u$ and $v$,
   $\sum_{k < N} d(k) v_k \le \sum_{k < N} d(k) u_k$ if and only if
   $\sum_{k < N} d(k + 1) v_k \le \sum_{k < N} d(k + 1) u_k$: waiting one step does not change the
   comparison of two plans;
4. there is $\gamma$ such that for every $N$ and every real sequence $u$,
   $\sum_{k \le N} d(k) u_k = d(0) u_0 + \gamma \sum_{k < N} d(k) u_{k+1}$: the value of a plan is
   its first reward plus $\gamma$ times the value of the rest of the plan seen one step later.

Source: derived here. Background: R. H. Strotz, *Myopia and Inconsistency in Dynamic Utility
Maximization*, Review of Economic Studies 23, 1955 (not read; unverified). -/
theorem time_consistent_tfae {d : ℕ → ℝ} (hd : ∀ t, 0 < d t) :
    List.TFAE [
      ∀ s t : ℕ, ∀ x y : ℝ, 0 < x → 0 < y →
        (d t * y ≤ d s * x ↔ d (t + 1) * y ≤ d (s + 1) * x),
      ∃ γ, 0 < γ ∧ ∀ t, d t = d 0 * γ ^ t,
      ∀ (N : ℕ) (u v : ℕ → ℝ), ∑ k ∈ range N, d k * v k ≤ ∑ k ∈ range N, d k * u k ↔
        ∑ k ∈ range N, d (k + 1) * v k ≤ ∑ k ∈ range N, d (k + 1) * u k,
      ∃ γ, ∀ (N : ℕ) (u : ℕ → ℝ), ∑ k ∈ range (N + 1), d k * u k =
        d 0 * u 0 + γ * ∑ k ∈ range N, d k * u (k + 1)] := by
  tfae_have 1 → 2 := by
    intro h
    refine geometric_of_ratio hd fun t => le_antisymm ?_ ?_
    · have := (h 0 t (d t) (d 0) (hd t) (hd 0)).1 (le_of_eq (mul_comm _ _))
      linarith
    · have := (h t 0 (d 0) (d t) (hd 0) (hd t)).1 (le_of_eq (mul_comm _ _))
      linarith
  tfae_have 2 → 3 := by
    rintro ⟨γ, hγ, hdγ⟩ N u v
    have hs : ∀ w : ℕ → ℝ, ∑ k ∈ range N, d (k + 1) * w k = γ * ∑ k ∈ range N, d k * w k :=
      fun w => by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [hdγ (k + 1), hdγ k, pow_succ]
        ring
    rw [hs, hs]
    exact ⟨fun h => mul_le_mul_of_nonneg_left h hγ.le, fun h => le_of_mul_le_mul_left h hγ⟩
  tfae_have 3 → 1 := by
    intro h s t x y _ _
    have hs : s < max s t + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    have ht : t < max s t + 1 := Nat.lt_succ_of_le (le_max_right _ _)
    have := h (max s t + 1) (fun k => if k = s then x else 0) (fun k => if k = t then y else 0)
    rwa [sum_mul_single d hs, sum_mul_single d ht, sum_mul_single (fun k => d (k + 1)) hs,
      sum_mul_single (fun k => d (k + 1)) ht] at this
  tfae_have 2 → 4 := by
    rintro ⟨γ, -, hdγ⟩
    refine ⟨γ, fun N u => ?_⟩
    rw [sum_range_succ', add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hdγ (k + 1), hdγ k, pow_succ]
    ring
  tfae_have 4 → 2 := by
    rintro ⟨γ, hrec⟩
    refine geometric_of_ratio hd fun t => ?_
    have key : ∀ t, d (t + 1) = γ * d t := fun t => by
      have := hrec (t + 1) fun k => if k = t + 1 then 1 else 0
      rw [sum_mul_single d (Nat.lt_succ_self _)] at this
      have h2 : ∑ k ∈ range (t + 1), d k * (if k + 1 = t + 1 then (1 : ℝ) else 0) = d t * 1 := by
        simp only [Nat.add_right_cancel_iff]
        exact sum_mul_single d (Nat.lt_succ_self _) 1
      rw [h2] at this
      simpa using this
    rw [key t, key 0]
    ring
  tfae_finish

/-! ### Reversals -/

/-- **Weights that are not geometric reverse preferences.**

1. Let $d(0), d(1), \dots$ be positive real numbers, and assume that there is no $\gamma > 0$ with
   $d(t) = d(0) \gamma^t$ for every $t$. Then there are delays $s$ and $t$ and rewards $x, y > 0$
   with $d(s + 1) x < d(t + 1) y$ and $d(t) y < d(s) x$. Consider the plan that gives the reward $x$
   at time $s + 1$ and the plan that gives the reward $y$ at time $t + 1$, valued from a time by the
   weights of the delays from that time: seen from time $0$ the reward $y$ is preferred, seen from
   time $1$ the reward $x$. Precisely, for every horizon $N \ge \max(s, t) + 2$, the value of the
   first plan from time $0$, $\sum_{k < N} d(k) u_k$ with $u_{s+1} = x$ and $u_k = 0$ otherwise, is
   strictly smaller than that of the second, and its value from time $1$,
   $\sum_{k < N} d(k) u_{k+1}$, is strictly larger.
2. For the hyperbolic weights $h(t) = 1 / (t + 1)$: $h(1) \cdot 1 < h(2) \cdot \frac{8}{5}$ and
   $h(1) \cdot \frac{8}{5} < h(0) \cdot 1$, so seen from time $0$ the reward $\frac{8}{5}$ at
   time $2$ is preferred to the reward $1$ at time $1$, and seen from time $1$ the reward $1$ is
   preferred; and there is no $\gamma > 0$ with $h(t) = h(0) \gamma^t$ for every $t$.

Source: derived here. Background: R. H. Strotz, *Myopia and Inconsistency in Dynamic Utility
Maximization*, Review of Economic Studies 23, 1955 (not read; unverified). -/
theorem exists_preference_reversal :
    (∀ d : ℕ → ℝ, (∀ t, 0 < d t) → (¬ ∃ γ, 0 < γ ∧ ∀ t, d t = d 0 * γ ^ t) →
      ∃ s t : ℕ, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
        d (s + 1) * x < d (t + 1) * y ∧ d t * y < d s * x ∧
        ∀ N, max s t + 2 ≤ N →
          ∑ k ∈ range N, d k * (if k = s + 1 then x else 0) <
            ∑ k ∈ range N, d k * (if k = t + 1 then y else 0) ∧
          ∑ k ∈ range N, d k * (if k + 1 = t + 1 then y else 0) <
            ∑ k ∈ range N, d k * (if k + 1 = s + 1 then x else 0)) ∧
    ∀ h : ℕ → ℝ, (∀ t, h t = 1 / ((t : ℝ) + 1)) →
      h 1 * 1 < h 2 * (8 / 5) ∧ h 1 * (8 / 5) < h 0 * 1 ∧
      ¬ ∃ γ, 0 < γ ∧ ∀ t, h t = h 0 * γ ^ t := by
  refine ⟨fun d hd hgeo => ?_, fun h hh => ?_⟩
  · -- two ratios `d (a + 1) / d a < d (b + 1) / d b`
    obtain ⟨a, b, hab⟩ : ∃ a b, d (a + 1) * d b < d (b + 1) * d a := by
      by_contra hcon
      push Not at hcon
      exact hgeo (geometric_of_ratio hd fun t => le_antisymm (by linarith [hcon 0 t])
        (by linarith [hcon t 0]))
    have ha := hd a
    have ha' := hd (a + 1)
    have hb := hd b
    have hb' := hd (b + 1)
    -- the ratio `x / y` is the mean of `d b / d a` and `d (b + 1) / d (a + 1)`
    set x := d b * d (a + 1) + d (b + 1) * d a with hx
    set y := 2 * d a * d (a + 1) with hy
    have hx0 : 0 < x := by positivity
    have hy0 : 0 < y := by positivity
    have h1 : d (a + 1) * x < d (b + 1) * y := by
      rw [hx, hy]
      nlinarith [mul_lt_mul_of_pos_left hab ha']
    have h2 : d b * y < d a * x := by
      rw [hx, hy]
      nlinarith [mul_lt_mul_of_pos_left hab ha]
    refine ⟨a, b, x, y, hx0, hy0, h1, h2, fun N hN => ?_⟩
    have hsa : a + 1 < N := by omega
    have hsb : b + 1 < N := by omega
    have hta : a < N := by omega
    have htb : b < N := by omega
    simp only [Nat.add_right_cancel_iff]
    rw [sum_mul_single d hsa, sum_mul_single d hsb, sum_mul_single d hta, sum_mul_single d htb]
    exact ⟨h1, h2⟩
  · refine ⟨by rw [hh, hh]; norm_num, by rw [hh, hh]; norm_num, ?_⟩
    rintro ⟨γ, -, hγ⟩
    have h1 := hγ 1
    have h2 := hγ 2
    rw [hh, hh] at h1 h2
    norm_num at h1 h2
    rw [← h1] at h2
    norm_num at h2

end Cslib.Algorithms.Lean.MarkovDecision.TimeConsistentDiscounting
