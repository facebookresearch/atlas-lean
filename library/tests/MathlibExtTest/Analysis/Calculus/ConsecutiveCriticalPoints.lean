/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ConsecutiveCriticalPoints

open Set Real Polynomial

example {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (hn : ∀ x ∈ Ioo (-1 : ℝ) 1, deriv f x ≠ 0) (hp : deriv f 0 = 1) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < deriv f x :=
  deriv_pos_on_Ioo_of_nonvanishing (fun x _ => h x) hn ⟨0, by norm_num, by rw [hp]; norm_num⟩

-- Descending endpoint values rule out the increasing branch, including at the endpoints.
example {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x ≠ 0) (he : f 1 < f 0) : StrictAntiOn f (Icc 0 1) := by
  refine (strictMonoOn_or_strictAntiOn_Icc_of_deriv_nonvanishing h.continuous.continuousOn
    (fun x _ => h x) hn).resolve_left ?_
  exact fun hm => not_lt_of_ge he.le (hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp) zero_lt_one)

private noncomputable def cubic (d : ℝ) : ℝ[X] := X ^ 3 - C 3 * X + C d

private theorem critical (d x : ℝ) : (cubic d).derivative.IsRoot x ↔ x = -1 ∨ x = 1 := by
  have hv : (cubic d).derivative.eval x = 3 * x ^ 2 - 3 := by
    norm_num [cubic, derivative_X_pow]
  rw [Polynomial.IsRoot, hv]
  constructor
  · intro h
    have hz : (x + 1) * (x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

private def lo (d : ℝ) : {x : ℝ // (cubic d).derivative.IsRoot x} :=
  ⟨-1, (critical _ _).mpr (Or.inl rfl)⟩

private def hi (d : ℝ) : {x : ℝ // (cubic d).derivative.IsRoot x} :=
  ⟨1, (critical _ _).mpr (Or.inr rfl)⟩

private theorem adjacent (d : ℝ) : lo d ⋖ hi d := by
  refine ⟨by change (-1 : ℝ) < 1; norm_num, ?_⟩
  intro z h₁ h₂
  change (-1 : ℝ) < z.1 at h₁
  change z.1 < 1 at h₂
  rcases (critical d z).mp z.2 with h | h <;> linarith

-- For the cubic x³ − 3x, the only root between its two critical points is zero.
example {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hr : (cubic 0).IsRoot x) : x = 0 :=
  subsingleton_roots_between_consecutive_critical_points (adjacent 0) ⟨hx, hr⟩
    ⟨by norm_num [lo, hi], by simp [IsRoot, cubic]⟩

example : ∃! x : ℝ, x ∈ Ioo (-1 : ℝ) 1 ∧ (cubic 0).IsRoot x := by
  apply (existsUnique_root_between_critical_points_iff (adjacent 0)).mpr
  norm_num [lo, hi, cubic]

-- Adding two moves a root to the right endpoint. The open interval excludes it.
example : ¬ ∃! x : ℝ, x ∈ Ioo (-1 : ℝ) 1 ∧ (cubic 2).IsRoot x := by
  intro h
  have hs := (existsUnique_root_between_critical_points_iff (adjacent 2)).mp h
  norm_num [lo, hi, cubic] at hs
