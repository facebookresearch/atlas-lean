/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.FollowTheLeaderUnitBall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for follow the leader on the unit ball

* `canonical_run`: the points $-\Theta_t/\|\Theta_t\|$, read as $0$ when $\Theta_t = 0$, form a run
  of the leader.
* `one_round`: after one round the regret is $\|f_0\| + \langle f_0, x_0 \rangle$, between $0$ and
  $2\|f_0\|$.
* `zero_losses`: with all losses $0$ the regret is $0$ for every sequence of points.
* `constant_losses`: with the same loss $v \ne 0$ in every round, every run of the leader has the
  regret $\|v\| + \langle v, x_0 \rangle$ after $n \ge 1$ rounds, and the logarithmic bound holds
  with $G = L = \|v\|$.
* `plane_three_rounds`: in the plane, the losses $(3, 4)$, $(-6, -4)$, $(0, 4)$ and the points
  $-\Theta_t/\|\Theta_t\|$, with $0$ in round $0$: the round terms are $5$, $24/5$ and $2$, the
  bounds $\|f_t\|^2/(2\|\Theta_t\|)$ of the last two are $26/5$ and $8/3$, and the regret after
  three rounds is $59/5$.
* `alternating_on_interval`: on the real line, the losses $1/2, -1, 1, -1, \dots$ and the points
  $-\Theta_t/|\Theta_t|$, with $0$ in round $0$: the regret after $n \ge 1$ rounds is $n - 1/2$,
  and the term of round $1$, where the sum changes sign from $1/2$ to $-1/2$, is $1$.
* `cancelling_losses`: on the real line, the losses $1, -1, 1, -1, \dots$: the points
  $-\Theta_t/|\Theta_t|$, with $0$ when $\Theta_t = 0$, have the regret $3$ after $5$ rounds, while
  the points that are all $-1$ form another run of the leader, with the regret $0$ after $4$ rounds.
-/

namespace CSLibExtTest.MachineLearning.FollowTheLeaderUnitBall

open Finset
open scoped InnerProductSpace
open Cslib.MachineLearning.FollowTheLeaderUnitBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The points $-\Theta_t/\|\Theta_t\|$, read as $0$ when $\Theta_t = 0$, form a run of follow
the leader on the closed unit ball.** -/
theorem canonical_run (f : ℕ → E) :
    IsLeaderRun f (fun t => -(‖lossSum f t‖⁻¹ • lossSum f t)) := by
  intro t
  refine ⟨?_, fun _ => rfl⟩
  by_cases h : lossSum f t = 0
  · simp [h]
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- **After one round the regret of a run of the leader is $\|f_0\| + \langle f_0, x_0 \rangle$,
between $0$ and $2\|f_0\|$.** -/
theorem one_round {f x : ℕ → E} (hx : IsLeaderRun f x) :
    regret f x 1 = ‖f 0‖ + ⟪f 0, x 0⟫_ℝ ∧ 0 ≤ regret f x 1 ∧ regret f x 1 ≤ 2 * ‖f 0‖ := by
  obtain ⟨h1, -, h3, -, h5⟩ := regret_eq_sum_terms hx
  have hz : lossSum f 0 = 0 := by simp [lossSum]
  obtain ⟨he, hle⟩ := h5 0 hz
  rw [h1, sum_range_one]
  refine ⟨he, h3 0, ?_⟩
  rw [he]
  exact hle

/-- **With all losses $0$ the regret is $0$, for every sequence of points and every number of
rounds.** -/
theorem zero_losses (x : ℕ → E) (n : ℕ) : regret (fun _ => (0 : E)) x n = 0 := by
  rw [(isLeaderRun_iff_and_regret_eq _).2 x n]
  simp [lossSum]

-- The sum of `t` copies of `v`.
private theorem lossSum_const (v : E) (t : ℕ) : lossSum (fun _ => v) t = (t : ℝ) • v := by
  simp [lossSum, Nat.cast_smul_eq_nsmul]

/-- **With the same nonzero loss $v$ in every round, every run of the leader has the regret
$\|v\| + \langle v, x_0 \rangle$ after $n \ge 1$ rounds, at most the logarithmic bound with
$G = L = \|v\|$.** -/
theorem constant_losses {v : E} (hv : v ≠ 0) {x : ℕ → E} (hx : IsLeaderRun (fun _ => v) x)
    {n : ℕ} (hn : 1 ≤ n) :
    regret (fun _ => v) x n = ‖v‖ + ⟪v, x 0⟫_ℝ ∧
      regret (fun _ => v) x n ≤ 2 * ‖v‖ + ‖v‖ ^ 2 / (2 * ‖v‖) * (1 + Real.log n) := by
  obtain ⟨h1, -, -, -, h5⟩ := regret_eq_sum_terms hx
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨?_, regret_le_log hx hn (fun _ _ => le_rfl) hvn fun t _ _ => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hz : ∀ t, 1 ≤ t →
        ‖lossSum (fun _ => v) (t + 1)‖ - ‖lossSum (fun _ => v) t‖ + ⟪v, x t⟫_ℝ = 0 := by
      intro t ht
      have ht' : (0 : ℝ) < t := by exact_mod_cast ht
      have hne : lossSum (fun _ => v) t ≠ 0 := by
        rw [lossSum_const]
        exact smul_ne_zero ht'.ne' hv
      rw [(hx t).2 hne, lossSum_const, lossSum_const, norm_smul, norm_smul, inner_neg_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [Real.norm_eq_abs, Nat.abs_cast]
      push_cast
      field_simp
      ring
    have h0 := (h5 0 (by simp [lossSum])).1
    rw [h1, sum_range_succ', sum_eq_zero fun t _ => hz (t + 1) (by omega), zero_add]
    exact h0
  · rw [lossSum_const, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]

-- The norm of a vector of the plane.
private theorem norm_pair (a b : ℝ) : ‖!₂[a, b]‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

-- The inner product of two vectors of the plane.
private theorem inner_pair (a b c d : ℝ) : ⟪!₂[a, b], !₂[c, d]⟫_ℝ = a * c + b * d := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

-- The square root of the square of a nonnegative number.
private theorem sqrt_sq_eq (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : b = a ^ 2) : √b = a := by
  rw [hb, Real.sqrt_sq ha]

/-- The losses $(3, 4)$, $(-6, -4)$, $(0, 4)$ in the plane, then $0$. -/
noncomputable def planeLoss (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then !₂[3, 4] else if t = 1 then !₂[-6, -4] else if t = 2 then !₂[0, 4] else 0

-- The sums of the plane losses.
private theorem planeSums :
    lossSum planeLoss 1 = !₂[3, 4] ∧ lossSum planeLoss 2 = !₂[-3, 0] ∧
      lossSum planeLoss 3 = !₂[-3, 4] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;> norm_num [lossSum, sum_range_succ, planeLoss]

/-- **In the plane, with the losses $(3, 4)$, $(-6, -4)$, $(0, 4)$ and the points
$-\Theta_t/\|\Theta_t\|$, with $0$ in round $0$, the round terms are $5$, $24/5$ and $2$, the
bounds $\|f_t\|^2/(2\|\Theta_t\|)$ of the last two are $26/5$ and $8/3$, and the regret after three
rounds is $59/5$.** -/
theorem plane_three_rounds :
    let x := fun t => -(‖lossSum planeLoss t‖⁻¹ • lossSum planeLoss t)
    ‖lossSum planeLoss 1‖ - ‖lossSum planeLoss 0‖ + ⟪planeLoss 0, x 0⟫_ℝ = 5 ∧
    ‖lossSum planeLoss 2‖ - ‖lossSum planeLoss 1‖ + ⟪planeLoss 1, x 1⟫_ℝ = 24 / 5 ∧
    ‖lossSum planeLoss 3‖ - ‖lossSum planeLoss 2‖ + ⟪planeLoss 2, x 2⟫_ℝ = 2 ∧
    ‖planeLoss 1‖ ^ 2 / (2 * ‖lossSum planeLoss 1‖) = 26 / 5 ∧
    ‖planeLoss 2‖ ^ 2 / (2 * ‖lossSum planeLoss 2‖) = 8 / 3 ∧
    regret planeLoss x 3 = 59 / 5 := by
  intro x
  obtain ⟨s1, s2, s3⟩ := planeSums
  have s0 : lossSum planeLoss 0 = 0 := by simp [lossSum]
  have n1 : ‖lossSum planeLoss 1‖ = 5 := by
    rw [s1, norm_pair]; exact sqrt_sq_eq 5 (by norm_num) _ (by norm_num)
  have n2 : ‖lossSum planeLoss 2‖ = 3 := by
    rw [s2, norm_pair]; exact sqrt_sq_eq 3 (by norm_num) _ (by norm_num)
  have n3 : ‖lossSum planeLoss 3‖ = 5 := by
    rw [s3, norm_pair]; exact sqrt_sq_eq 5 (by norm_num) _ (by norm_num)
  have f0 : planeLoss 0 = !₂[3, 4] := by simp [planeLoss]
  have f1 : planeLoss 1 = !₂[-6, -4] := by simp [planeLoss]
  have f2 : planeLoss 2 = !₂[0, 4] := by simp [planeLoss]
  have i0 : ⟪planeLoss 0, x 0⟫_ℝ = 0 := by simp [x, s0]
  have i1 : ⟪planeLoss 1, x 1⟫_ℝ = 34 / 5 := by
    change ⟪planeLoss 1, -(‖lossSum planeLoss 1‖⁻¹ • lossSum planeLoss 1)⟫_ℝ = 34 / 5
    rw [n1, s1, f1, inner_neg_right, real_inner_smul_right, inner_pair]
    norm_num
  have i2 : ⟪planeLoss 2, x 2⟫_ℝ = 0 := by
    change ⟪planeLoss 2, -(‖lossSum planeLoss 2‖⁻¹ • lossSum planeLoss 2)⟫_ℝ = 0
    rw [n2, s2, f2, inner_neg_right, real_inner_smul_right, inner_pair]
    norm_num
  have m1 : ‖planeLoss 1‖ = √52 := by rw [f1, norm_pair]; norm_num
  have m2 : ‖planeLoss 2‖ = 4 := by
    rw [f2, norm_pair]; exact sqrt_sq_eq 4 (by norm_num) _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [n1, s0, norm_zero, i0]; norm_num
  · rw [n2, n1, i1]; norm_num
  · rw [n3, n2, i2]; norm_num
  · rw [m1, n1, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [m2, n2]; norm_num
  · rw [(isLeaderRun_iff_and_regret_eq _).2 x 3, n3]
    simp only [sum_range_succ, sum_range_zero, i0, i1, i2]
    norm_num

/-- **On the real line, with the losses $1/2, -1, 1, -1, \dots$ and the points
$-\Theta_t/|\Theta_t|$, with $0$ in round $0$, the regret after $n \ge 1$ rounds is $n - 1/2$, and
the term of round $1$, where the sum of the losses goes from $1/2$ to $-1/2$, is $1$.** -/
theorem alternating_on_interval {n : ℕ} (hn : 1 ≤ n) :
    let x := fun t => -(‖lossSum (alternatingLoss (1 : ℝ)) t‖⁻¹ • lossSum (alternatingLoss 1) t)
    regret (alternatingLoss (1 : ℝ)) x n = n - 1 / 2 ∧
    |lossSum (alternatingLoss (1 : ℝ)) 2| - |lossSum (alternatingLoss (1 : ℝ)) 1| +
      alternatingLoss 1 1 * x 1 = 1 := by
  intro x
  have hx : IsLeaderRun (alternatingLoss (1 : ℝ)) x := canonical_run _
  have h := ((regret_alternatingLoss (e := (1 : ℝ)) (by simp) hx).2 n hn).1
  have hx0 : x 0 = 0 := by simp [x, lossSum]
  have l1 : lossSum (alternatingLoss (1 : ℝ)) 1 = 1 / 2 := by
    simp [lossSum, alternatingLoss]
  have l2 : lossSum (alternatingLoss (1 : ℝ)) 2 = -(1 / 2) := by
    simp [lossSum, sum_range_succ, alternatingLoss]
    norm_num
  have ht := (interval_leader hx (t := 1) (by rw [l1]; norm_num)).2
  rw [hx0, inner_zero_right] at h
  refine ⟨by rw [h]; ring, ?_⟩
  rw [ht, l1, l2]
  norm_num

-- The sums of the losses `1, -1, 1, -1, …` are `0` after an even number of rounds and `1` after
-- an odd one.
private theorem lossSum_cancel (t : ℕ) :
    lossSum (fun s => (-1 : ℝ) ^ s) t = if Even t then 0 else 1 := by
  induction t with
  | zero => simp [lossSum]
  | succ t ih =>
    rw [lossSum, sum_range_succ, ← lossSum, ih]
    rcases Nat.even_or_odd t with h | h
    · have h' : ¬ Even (t + 1) := Nat.not_even_iff_odd.mpr h.add_one
      simp only [h, h', ↓reduceIte, h.neg_one_pow]
      norm_num
    · have h' : Even (t + 1) := h.add_one
      simp only [Nat.not_even_iff_odd.mpr h, h', ↓reduceIte, h.neg_one_pow]
      norm_num

/-- **On the real line, with the losses $1, -1, 1, -1, \dots$, the points $-\Theta_t/|\Theta_t|$,
with $0$ when $\Theta_t = 0$, have the regret $3$ after $5$ rounds, while the points that are all
$-1$ form another run of the leader, with the regret $0$ after $4$ rounds.** -/
theorem cancelling_losses :
    regret (fun s => (-1 : ℝ) ^ s)
        (fun t => -(‖lossSum (fun s => (-1 : ℝ) ^ s) t‖⁻¹ • lossSum (fun s => (-1 : ℝ) ^ s) t))
        5 = 3 ∧
      IsLeaderRun (fun s => (-1 : ℝ) ^ s) (fun _ => -1) ∧
      regret (fun s => (-1 : ℝ) ^ s) (fun _ => -1) 4 = 0 := by
  refine ⟨?_, fun t => ⟨by norm_num, fun h => ?_⟩, ?_⟩
  · rw [(isLeaderRun_iff_and_regret_eq _).2 _ 5]
    simp only [sum_range_succ, sum_range_zero, lossSum_cancel]
    norm_num [Nat.even_iff]
  · rw [lossSum_cancel] at h ⊢
    split_ifs at h ⊢ with he
    · exact absurd rfl h
    · norm_num
  · rw [(isLeaderRun_iff_and_regret_eq _).2 _ 4]
    simp only [sum_range_succ, sum_range_zero, lossSum_cancel]
    norm_num [Nat.even_iff]

end CSLibExtTest.MachineLearning.FollowTheLeaderUnitBall
