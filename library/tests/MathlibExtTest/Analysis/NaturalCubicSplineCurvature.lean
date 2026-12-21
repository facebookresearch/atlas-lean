/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.NaturalCubicSplineCurvature
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for the natural cubic spline curvature bound

The curvature bound is checked on a one-piece instance with an explicit linear
spline, where both curvature integrals are computed in closed form, and on a
two-piece instance with an interior join, where the bound is stated for every
spline and gives a concrete numerical estimate.
-/

namespace MathlibExtTest.Analysis.NaturalCubicSplineCurvature

open MathlibExt.Interpolation Polynomial

private lemma knots01_strictMono : StrictMono (![0, 1] : Fin 2 → ℝ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  norm_num

private lemma single_piece_spline :
    IsNaturalCubicSpline (![0, 1] : Fin 2 → ℝ)
      (fun j => (((![0, 1] : Fin 2 → ℝ) j) ^ 2)) (X : ℝ[X]).eval := by
  apply isNaturalCubicSpline_iff.mpr
  refine ⟨knots01_strictMono, fun _ => X, ?_, ?_, fun i => Fin.elim0 i, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun _ _ => rfl⟩
    norm_num [Polynomial.natDegree_X]
  · intro i
    fin_cases i
    norm_num [Polynomial.eval_X]
  · simp
  · simp

private lemma contDiff_sq : ContDiff ℝ 2 (fun x : ℝ => x ^ 2) := by fun_prop

private lemma contDiff_id_fun : ContDiff ℝ 2 (fun x : ℝ => x) := by fun_prop

private lemma second_sq (y : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => x ^ 2) y = 2 := by
  have g1 : deriv (fun x : ℝ => x ^ 2) = fun y => 2 * y := by
    funext y
    simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, g1]
  simp

private lemma second_id (y : ℝ) : iteratedDeriv 2 (fun x : ℝ => x) y = 0 := by
  have g1 : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := by
    funext y
    simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, g1]
  simp

private lemma second_Xeval (y : ℝ) : iteratedDeriv 2 (X : ℝ[X]).eval y = 0 := by
  have hfun : (fun x : ℝ => x) = (X : ℝ[X]).eval :=
    funext fun x => (Polynomial.eval_X (x := x)).symm
  rw [← hfun]
  exact second_id y

private lemma knots01_zero : (![0, 1] : Fin 2 → ℝ) 0 = 0 := by norm_num

private lemma knots01_one : (![0, 1] : Fin 2 → ℝ) (Fin.last 1) = 1 := by norm_num

private lemma second_sq_within (x : ℝ)
    (hx : x ∈ Set.Ioo ((![0, 1] : Fin 2 → ℝ) 0)
      ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) :
    iteratedDerivWithin 2 (fun x : ℝ => x ^ 2)
      (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) (Fin.last 1)))
      x = 2 := by
  have hUI : UniqueDiffOn ℝ
      (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) :=
    uniqueDiffOn_Icc (knots01_strictMono Fin.last_pos)
  have hxI : x ∈ Set.Icc ((![0, 1] : Fin 2 → ℝ) 0)
      ((![0, 1] : Fin 2 → ℝ) (Fin.last 1)) := ⟨hx.1.le, hx.2.le⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hUI contDiff_sq.contDiffAt hxI]
  exact second_sq x

private lemma second_Xeval_within (x : ℝ)
    (hx : x ∈ Set.Ioo ((![0, 1] : Fin 2 → ℝ) 0)
      ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) :
    iteratedDerivWithin 2 (X : ℝ[X]).eval
      (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) (Fin.last 1)))
      x = 0 := by
  have hUI : UniqueDiffOn ℝ
      (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) :=
    uniqueDiffOn_Icc (knots01_strictMono Fin.last_pos)
  have hxI : x ∈ Set.Icc ((![0, 1] : Fin 2 → ℝ) 0)
      ((![0, 1] : Fin 2 → ℝ) (Fin.last 1)) := ⟨hx.1.le, hx.2.le⟩
  have h_at : ContDiffAt ℝ 2 (X : ℝ[X]).eval x :=
    contDiff_id_fun.contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => Polynomial.eval_X (x := y)))
  rw [iteratedDerivWithin_eq_iteratedDeriv hUI h_at hxI]
  exact second_Xeval x

/-- One piece: the linear spline interpolating `x ^ 2` at `0, 1` has zero curvature. -/
example : (∫ x in ((![0, 1] : Fin 2 → ℝ) 0)..((![0, 1] : Fin 2 → ℝ) (Fin.last 1)),
      (iteratedDerivWithin 2 (X : ℝ[X]).eval
        (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0)
          ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) x) ^ 2) = 0 := by
  have hEq : Set.EqOn
      (fun x => (iteratedDerivWithin 2 (X : ℝ[X]).eval
        (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0)
          ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) x) ^ 2)
      (fun _ => (0 : ℝ))
      (Set.Ioo ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) :=
    fun x hx => by
      simp only [second_Xeval_within x hx]
      norm_num
  rw [intervalIntegral.integral_congr_Ioo_of_le
    (knots01_strictMono Fin.last_pos).le hEq,
    intervalIntegral.integral_zero]

/-- One piece: the spline curvature integral is at most `4`. -/
example : (∫ x in ((![0, 1] : Fin 2 → ℝ) 0)..((![0, 1] : Fin 2 → ℝ) (Fin.last 1)),
      (iteratedDerivWithin 2 (X : ℝ[X]).eval
        (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0)
          ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) x) ^ 2) ≤ 4 := by
  have hf : ContDiffOn ℝ 2 (fun x : ℝ => x ^ 2)
      (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) :=
    contDiff_sq.contDiffOn
  have hle := integral_sq_iteratedDerivWithin_le_of_isNaturalCubicSpline hf
    single_piece_spline
  have hRHS : (∫ x in ((![0, 1] : Fin 2 → ℝ) 0)..((![0, 1] : Fin 2 → ℝ)
      (Fin.last 1)),
      (iteratedDerivWithin 2 (fun x : ℝ => x ^ 2)
        (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0)
          ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) x) ^ 2) = 4 := by
    have hEq : Set.EqOn
        (fun x => (iteratedDerivWithin 2 (fun x : ℝ => x ^ 2)
          (Set.Icc ((![0, 1] : Fin 2 → ℝ) 0)
            ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) x) ^ 2)
        (fun _ => (2 : ℝ) ^ 2)
        (Set.Ioo ((![0, 1] : Fin 2 → ℝ) 0)
          ((![0, 1] : Fin 2 → ℝ) (Fin.last 1))) :=
      fun x hx => by simp only [second_sq_within x hx]
    rw [intervalIntegral.integral_congr_Ioo_of_le
      (knots01_strictMono Fin.last_pos).le hEq,
      intervalIntegral.integral_const, knots01_zero, knots01_one]
    norm_num [smul_eq_mul]
  rw [hRHS] at hle
  exact hle

private lemma knots012_strictMono : StrictMono (![0, 1, 2] : Fin 3 → ℝ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num

private lemma knots012_zero : (![0, 1, 2] : Fin 3 → ℝ) 0 = 0 := by norm_num

private lemma knots012_two : (![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2) = 2 := by
  norm_num

private lemma second_quad (y : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => 2 * x - x ^ 2) y = -2 := by
  have g1 : deriv (fun x : ℝ => 2 * x - x ^ 2) = fun x => 2 - 2 * x := by
    funext y
    have h := ((hasDerivAt_const_mul (2 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).deriv
    simpa using h
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, g1]
  simp

/-- Two pieces: every spline satisfies the numerical bound. -/
example : ∀ s : ℝ → ℝ,
    IsNaturalCubicSpline (![0, 1, 2] : Fin 3 → ℝ)
      (fun j => 2 * ((![0, 1, 2] : Fin 3 → ℝ) j)
        - ((![0, 1, 2] : Fin 3 → ℝ) j) ^ 2) s →
    (∫ x in ((![0, 1, 2] : Fin 3 → ℝ) 0)..((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2)),
      (iteratedDerivWithin 2 s
        (Set.Icc ((![0, 1, 2] : Fin 3 → ℝ) 0)
          ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2))) x) ^ 2) ≤ 8 := by
  intro s hs
  have hf : ContDiffOn ℝ 2 (fun x : ℝ => 2 * x - x ^ 2)
      (Set.Icc ((![0, 1, 2] : Fin 3 → ℝ) 0)
        ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2))) :=
    (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => 2 * x - x ^ 2)).contDiffOn
  have hle := integral_sq_iteratedDerivWithin_le_of_isNaturalCubicSpline hf hs
  have hRHS : (∫ x in ((![0, 1, 2] : Fin 3 → ℝ) 0)..((![0, 1, 2] : Fin 3 → ℝ)
      (Fin.last 2)),
      (iteratedDerivWithin 2 (fun x : ℝ => 2 * x - x ^ 2)
        (Set.Icc ((![0, 1, 2] : Fin 3 → ℝ) 0)
          ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2))) x) ^ 2) = 8 := by
    have h2 : ∀ x ∈ Set.Ioo ((![0, 1, 2] : Fin 3 → ℝ) 0)
        ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2)),
        iteratedDerivWithin 2 (fun x : ℝ => 2 * x - x ^ 2)
          (Set.Icc ((![0, 1, 2] : Fin 3 → ℝ) 0)
            ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2))) x = -2 := by
      intro x hx
      have hUI : UniqueDiffOn ℝ
          (Set.Icc ((![0, 1, 2] : Fin 3 → ℝ) 0)
            ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2))) :=
        uniqueDiffOn_Icc (knots012_strictMono Fin.last_pos)
      have hxI : x ∈ Set.Icc ((![0, 1, 2] : Fin 3 → ℝ) 0)
          ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2)) := ⟨hx.1.le, hx.2.le⟩
      have h_at : ContDiffAt ℝ 2 (fun x : ℝ => 2 * x - x ^ 2) x :=
        hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)
      rw [iteratedDerivWithin_eq_iteratedDeriv hUI h_at hxI]
      exact second_quad x
    have hEq : Set.EqOn
        (fun x => (iteratedDerivWithin 2 (fun x : ℝ => 2 * x - x ^ 2)
          (Set.Icc ((![0, 1, 2] : Fin 3 → ℝ) 0)
            ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2))) x) ^ 2)
        (fun _ => (-2 : ℝ) ^ 2)
        (Set.Ioo ((![0, 1, 2] : Fin 3 → ℝ) 0)
          ((![0, 1, 2] : Fin 3 → ℝ) (Fin.last 2))) :=
      fun x hx => by simp only [h2 x hx]
    rw [intervalIntegral.integral_congr_Ioo_of_le
      (knots012_strictMono Fin.last_pos).le hEq,
      intervalIntegral.integral_const, knots012_zero, knots012_two]
    norm_num [smul_eq_mul]
  rw [hRHS] at hle
  exact hle

end MathlibExtTest.Analysis.NaturalCubicSplineCurvature
