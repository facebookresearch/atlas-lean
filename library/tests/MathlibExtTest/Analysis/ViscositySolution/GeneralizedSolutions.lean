/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ViscositySolution.GeneralizedSolutions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the generalized solutions of the equation of a value function

The example of the reading ($\rho = 1$, $R_0 = R_1 = 1$, $a = 1/10$) with its numbers; the kink
point; the paths of the zigzag; $a = 0$; the end condition $R_0 e^{-\rho} < R_1$, which cannot
be weakened to an equality; the zigzag is not a viscosity solution; zero rewards; the paths of the
value function; the grid with $n = 1$ and $n = 2$, and without discount.
-/

namespace MathlibExtTest.Analysis.ViscositySolution.GeneralizedSolutions

open Real Set MathlibExt.Analysis.ViscositySolution

/-! ## The example of the reading -/

/-- `kinkPoint` with $\rho = 1$ and $R_0 = R_1 = 1$ is $1/2$. -/
theorem kinkPoint_one : kinkPoint 1 1 1 = 1 / 2 := by
  simp [kinkPoint]

/-- The end condition $1 \cdot e^{-1} < 1$ of the example. -/
theorem end_one : (1 : ℝ) * exp (-1) < 1 := by
  rw [one_mul]
  exact exp_lt_one_iff.2 (by norm_num)

/-- $e^{2/5}$ lies between $1.489$ and $1.493$ (Taylor bound of order $4$). -/
theorem exp_two_fifths : 1.489 < exp (2 / 5) ∧ exp (2 / 5) < 1.493 := by
  have h := Real.exp_bound (x := 2 / 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- `zigzag_solves_off_two_points`, item 1, and `zigzag_isViscositySupersolution`, item 4, with
$\rho = 1$, $R_0 = R_1 = 1$ and $a = 1/10$: $b = 3/5$, $W_a(3/5) = e^{2/5} \in (1.489, 1.493)$,
more than the largest reward $1$, and $V(3/5) = e^{-2/5} \in (0.669, 0.672)$. -/
example : (1 / 10 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧
    zigzag 1 1 1 (1 / 10) (3 / 5) = exp (2 / 5) ∧ exitValue 1 1 1 (3 / 5) = exp (-(2 / 5)) ∧
    exitValue 1 1 1 (3 / 5) < zigzag 1 1 1 (1 / 10) (3 / 5) ∧
    1.489 < exp (2 / 5) ∧ exp (2 / 5) < 1.493 ∧ 0.669 < exp (-(2 / 5)) ∧
    exp (-(2 / 5)) < 0.672 := by
  have hax : (1 / 10 : ℝ) < kinkPoint 1 1 1 := by rw [kinkPoint_one]; norm_num
  have hb : (3 / 5 : ℝ) = 1 / 10 + 1 - kinkPoint 1 1 1 := by rw [kinkPoint_one]; norm_num
  obtain ⟨hab, hb1, -⟩ :=
    zigzag_solves_off_two_points one_pos one_pos end_one (by norm_num) hax hb
  obtain ⟨-, -, -, hlt⟩ :=
    zigzag_isViscositySupersolution one_pos one_pos end_one (by norm_num) hax hb
  have hW : zigzag 1 1 1 (1 / 10) (3 / 5) = exp (2 / 5) := by
    unfold zigzag
    rw [show (3 / 5 : ℝ) - 1 / 10 = 1 / 2 by norm_num, abs_of_pos (by norm_num)]
    norm_num
  have hV : exitValue 1 1 1 (3 / 5) = exp (-(2 / 5)) := by
    unfold exitValue
    rw [max_eq_right (by norm_num)]
    norm_num
  obtain ⟨e1, e2⟩ := exp_two_fifths
  have hinv : exp (-(2 / 5)) = (exp (2 / 5))⁻¹ := exp_neg _
  have hpos : 0 < exp (2 / 5 : ℝ) := exp_pos _
  refine ⟨hab, hb1, hW, hV, hlt, e1, e2, ?_, ?_⟩
  · rw [hinv, lt_inv_comm₀ (by norm_num) hpos]
    linarith
  · rw [hinv, inv_lt_comm₀ hpos (by norm_num)]
    linarith

/-! ## The kink point -/

/-- `kinkPoint`: for $\rho > 0$ and $R_0, R_1 > 0$, the two terms of $V$ are equal at
$x_0 = (1 + \log(R_0/R_1)/\rho)/2$, so $V(x_0) = R_0 e^{-\rho x_0}$. -/
example {ρ R₀ R₁ : ℝ} (hρ : 0 < ρ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    R₀ * exp (-(ρ * kinkPoint ρ R₀ R₁)) = R₁ * exp (-(ρ * (1 - kinkPoint ρ R₀ R₁))) ∧
    exitValue ρ R₀ R₁ (kinkPoint ρ R₀ R₁) = R₀ * exp (-(ρ * kinkPoint ρ R₀ R₁)) := by
  have hL : exp (Real.log (R₀ / R₁)) = R₀ / R₁ := exp_log (div_pos hR₀ hR₁)
  have e : -(ρ * kinkPoint ρ R₀ R₁) =
      -(ρ * (1 - kinkPoint ρ R₀ R₁)) - Real.log (R₀ / R₁) := by
    unfold kinkPoint
    field_simp
    ring
  have heq : R₀ * exp (-(ρ * kinkPoint ρ R₀ R₁)) =
      R₁ * exp (-(ρ * (1 - kinkPoint ρ R₀ R₁))) := by
    rw [e, exp_sub, hL]
    field_simp
  exact ⟨heq, by rw [exitValue, heq, max_self]⟩

/-! ## The zigzag -/

/-- `zigzag_traps`, item 2, in the example: from $x = 3/10$ the path $\min(3/10 + t, 3/5)$ stays
in $(1/10, 3/5]$ for every $t \ge 0$, and it is at $b = 3/5$ from $t = 3/10$ on. -/
example (t : ℝ) (ht : 0 ≤ t) : min (3 / 10 + t) (3 / 5) ∈ Ioc (1 / 10 : ℝ) (3 / 5) ∧
    (3 / 10 ≤ t → min (3 / 10 + t) (3 / 5) = (3 / 5 : ℝ)) := by
  have hax : (1 / 10 : ℝ) < kinkPoint 1 1 1 := by rw [kinkPoint_one]; norm_num
  have hb : (3 / 5 : ℝ) = 1 / 10 + 1 - kinkPoint 1 1 1 := by rw [kinkPoint_one]; norm_num
  obtain ⟨-, -, hpath, -, -⟩ := zigzag_traps one_pos one_pos end_one (by norm_num) hax hb
  exact ⟨(hpath (3 / 10) ⟨by norm_num, by norm_num⟩).2.2 t ht,
    fun h => min_eq_right (by linarith)⟩

/-- `zigzag_solves_off_two_points`, item 4, with $a = 0$, $\rho = 1$ and $R_0 = R_1 = 1$: $b = 1/2$,
and $W_0(x) = e^{\min(x, 1 - x)}$ on $[0, 1]$ satisfies $W_0 = |W_0'|$ at every point of $(0, 1)$
other than $1/2$. -/
example : (∀ x ∈ Icc (0 : ℝ) 1, zigzag 1 1 1 0 x = exp (min x (1 - x))) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ 1 / 2 → DifferentiableAt ℝ (zigzag 1 1 1 0) x ∧
      zigzag 1 1 1 0 x = |deriv (zigzag 1 1 1 0) x| := by
  have hax : (0 : ℝ) < kinkPoint 1 1 1 := by rw [kinkPoint_one]; norm_num
  have hb : (1 / 2 : ℝ) = 0 + 1 - kinkPoint 1 1 1 := by rw [kinkPoint_one]; norm_num
  obtain ⟨-, -, -, -, -, -, -, -, hsol, -⟩ :=
    zigzag_solves_off_two_points one_pos one_pos end_one le_rfl hax hb
  refine ⟨fun x hx => ?_, fun x hx hx2 => ?_⟩
  · unfold zigzag
    rw [sub_zero, sub_zero, abs_of_nonneg hx.1, one_mul, one_mul, one_mul, one_mul]
    exact (Monotone.map_min fun s t hst => exp_le_exp.2 hst).symm
  · have := hsol x hx (ne_of_gt hx.1) hx2
    rwa [one_mul] at this

/-- `zigzag_solves_off_two_points` needs the strict end condition $R_0 e^{-\rho} < R_1$: for
$\rho \ge 0$, $R_0 \ge 0$ and $R_1 = R_0 e^{-\rho}$, every $W_a$ is $x \mapsto R_0 e^{-\rho x}$, so
different $a$ give the same function. -/
example {ρ R₀ : ℝ} (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (a x : ℝ) :
    zigzag ρ R₀ (R₀ * exp (-ρ)) a x = R₀ * exp (-(ρ * x)) := by
  unfold zigzag
  rw [mul_assoc, ← exp_add, show -ρ + ρ * (1 - x) = -(ρ * x) by ring]
  refine min_eq_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hR₀)
  nlinarith [mul_nonneg hρ (by linarith [neg_abs_le (x - a)] : 0 ≤ |x - a| - a + x)]

/-- `exitValue_isViscositySolution_unique`, item 3, with `zigzag_isViscositySupersolution`,
item 4: for $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and $0 \le a < x_0$, $W_a$ is not a
viscosity solution on $(0, 1)$, since it would equal $V$ on $[0, 1]$ while $W_a(b) > V(b)$. -/
example {ρ R₀ R₁ a : ℝ} (hρ : 0 < ρ) (hR₀ : 0 < R₀) (h₁ : R₀ * exp (-ρ) < R₁) (ha : 0 ≤ a)
    (hax : a < kinkPoint ρ R₀ R₁) :
    ¬ IsViscositySolution (exitHamiltonian ρ) (Ioo 0 1) (zigzag ρ R₀ R₁ a) := by
  intro hsol
  obtain ⟨hab, hb1, ⟨L, hL⟩, hW0, hW1, -⟩ := zigzag_solves_off_two_points hρ hR₀ h₁ ha hax rfl
  obtain ⟨-, -, -, hlt⟩ := zigzag_isViscositySupersolution hρ hR₀ h₁ ha hax rfl
  have hR₁ : 0 < R₁ := lt_of_le_of_lt (by positivity) h₁
  -- the other end condition holds since `0 ≤ a < x₀`
  have h₀ : R₁ * exp (-ρ) ≤ R₀ := by
    have hx0 : 0 < kinkPoint ρ R₀ R₁ := lt_of_le_of_lt ha hax
    have h2 : -1 < Real.log (R₀ / R₁) / ρ := by unfold kinkPoint at hx0; linarith
    have hl : -ρ < Real.log (R₀ / R₁) := by have := (lt_div_iff₀ hρ).1 h2; linarith
    have := exp_lt_exp.2 hl
    rw [exp_log (div_pos hR₀ hR₁), lt_div_iff₀ hR₁] at this
    linarith
  obtain ⟨-, -, -, -, huniq⟩ := exitValue_isViscositySolution_unique hρ h₀ h₁.le
  have := huniq _ hL.continuousOn hW0 hW1 hsol ⟨by linarith, hb1.le⟩
  linarith

/-! ## The value function -/

/-- `exitValue_isViscositySolution_unique`, items 2 and 3, with $R_0 = R_1 = 0$: for $\rho > 0$,
$V = 0$ is a viscosity solution on $(0, 1)$, and every viscosity solution that is continuous on
$[0, 1]$ with zero end values is $0$ on $[0, 1]$. -/
example {ρ : ℝ} (hρ : 0 < ρ) :
    IsViscositySolution (exitHamiltonian ρ) (Ioo 0 1) (exitValue ρ 0 0) ∧
      (∀ x, exitValue ρ 0 0 x = 0) ∧
      ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) → u 0 = 0 → u 1 = 0 →
        IsViscositySolution (exitHamiltonian ρ) (Ioo 0 1) u → ∀ x ∈ Icc (0 : ℝ) 1, u x = 0 := by
  obtain ⟨-, -, -, hV, huniq⟩ :=
    exitValue_isViscositySolution_unique hρ (by simp) (by simp) (R₀ := 0) (R₁ := 0)
  have h0 : ∀ x, exitValue ρ 0 0 x = 0 := fun x => by simp [exitValue]
  refine ⟨hV, h0, fun u hu hu0 hu1 hsol x hx => ?_⟩
  rw [huniq u hu hu0 hu1 hsol hx, h0]

/-- `isGreatest_exitValue` with $\rho = 1$, $R_0 = R_1 = 1$ and $x = 1/2$: the path
$p(t) = |t - 1/2|$ is at the end $0$ at time $1/2$ and at the end $1$ at time $3/2$, and both
rewards $e^{-1/2}$ and $e^{-3/2}$ are at most $V(1/2) = e^{-1/2}$. -/
example : exitValue 1 1 1 (1 / 2) = exp (-(1 / 2)) ∧
    1 * exp (-(1 * (3 / 2))) ≤ exitValue 1 1 1 (1 / 2) := by
  have hV : exitValue 1 1 1 (1 / 2) = exp (-(1 / 2)) := by
    unfold exitValue
    norm_num
  have hmax := isGreatest_exitValue (ρ := 1) (R₀ := 1) (R₁ := 1) zero_le_one zero_le_one
    zero_le_one (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨hV, hmax.2 ⟨fun t => |t - 1 / 2|, 3 / 2, LipschitzWith.of_dist_le_mul fun s t => ?_,
    by norm_num, by norm_num, Or.inr ⟨by norm_num, rfl⟩⟩⟩
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [sub_sub_sub_cancel_right])

/-- `isGreatest_exitValue` without discount ($\rho = 0$): for $R_0, R_1 \ge 0$ and $x \in [0, 1]$,
the largest reward is $\max(R_0, R_1)$. -/
example {R₀ R₁ x : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hx : x ∈ Icc (0 : ℝ) 1) :
    IsGreatest {r | ∃ (p : ℝ → ℝ) (τ : ℝ), LipschitzWith 1 p ∧ p 0 = x ∧ 0 ≤ τ ∧
      ((p τ = 0 ∧ r = R₀ * exp (-(0 * τ))) ∨ (p τ = 1 ∧ r = R₁ * exp (-(0 * τ))))}
      (max R₀ R₁) := by
  have := isGreatest_exitValue le_rfl hR₀ hR₁ hx
  simpa [exitValue] using this

/-! ## The grid -/

/-- `grid_eq_exitValue_iff` with $n = 1$: there is no interior point, and the theorem gives
$V(0) = R_0$ and $V(1) = R_1$. -/
example {ρ R₀ R₁ : ℝ} (hρ : 0 < ρ) (h₀ : R₁ * exp (-ρ) ≤ R₀) (h₁ : R₀ * exp (-ρ) ≤ R₁) :
    exitValue ρ R₀ R₁ 0 = R₀ ∧ exitValue ρ R₀ R₁ 1 = R₁ := by
  have h := (grid_eq_exitValue_iff hρ h₀ h₁ le_rfl (fun k => if k = 0 then R₀ else R₁)).1
    ⟨rfl, rfl, fun k hk hk1 => by omega⟩
  have e0 := h 0 (Nat.zero_le _)
  have e1 := h 1 le_rfl
  norm_num at e0 e1
  exact ⟨e0.symm, e1.symm⟩

/-- `grid_eq_exitValue_iff` with $n = 2$: the only interior value is
$v_1 = e^{-\rho/2} \max(R_0, R_1)$, and it equals $V(1/2)$. -/
example {ρ R₀ R₁ : ℝ} (hρ : 0 < ρ) (h₀ : R₁ * exp (-ρ) ≤ R₀) (h₁ : R₀ * exp (-ρ) ≤ R₁) :
    exitValue ρ R₀ R₁ (1 / 2) = exp (-(ρ / 2)) * max R₀ R₁ := by
  have h := (grid_eq_exitValue_iff hρ h₀ h₁ (by norm_num : 1 ≤ 2)
    (fun k => if k = 0 then R₀ else if k = 1 then exp (-(ρ / 2)) * max R₀ R₁ else R₁)).1
    ⟨rfl, rfl, fun k hk hk2 => by
      obtain rfl : k = 1 := by omega
      norm_num⟩
  have e1 := h 1 (by norm_num)
  norm_num at e1
  exact e1.symm

/-- `grid_eq_exitValue_iff` needs $\rho > 0$: without discount, $n = 3$ and $R_0 = R_1 = 1$, the
values $1, 2, 2, 1$ satisfy $v_k = \max(v_{k-1}, v_{k+1})$ for $k = 1, 2$ but differ from
$V(1/3) = 1$. -/
example : let v : ℕ → ℝ := fun k => if k = 1 ∨ k = 2 then 2 else 1
    v 0 = 1 ∧ v 3 = 1 ∧
      (∀ k, 0 < k → k < 3 → v k = exp (-(0 / 3)) * max (v (k - 1)) (v (k + 1))) ∧
      v 1 ≠ exitValue 0 1 1 (1 / 3) := by
  intro v
  refine ⟨by norm_num [v], by norm_num [v], fun k hk hk3 => ?_, ?_⟩
  · interval_cases k <;> norm_num [v]
  · norm_num [v, exitValue]
end MathlibExtTest.Analysis.ViscositySolution.GeneralizedSolutions
