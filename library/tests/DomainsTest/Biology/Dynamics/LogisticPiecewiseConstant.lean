/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LogisticPiecewiseConstant
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for logistic equations with piecewise constant arguments

The exact one-step map $E_{A,b}$ at $A = 0$; the exact discretization applied to the solution
$1/(1 + t)$ of $x' = -x^2$ and to a constant solution; the fixed point $1/2$ of $E_{1,2}$; the
diagonal Jacobian entry for the frozen term $A(x) = 3 - x$; and the Schur–Cohn criterion for
$\lambda^2 - \lambda/2 - 1/4$, whose roots lie in the open unit disk, and for $\lambda^2 - \lambda$,
with the root $1$.
-/

@[expose] public section

open Real Set
open Domains.Biology.Dynamics.LogisticPiecewiseConstant

namespace DomainsTest.Biology.Dynamics.LogisticPiecewiseConstant

/-- At $A = 0$ the one-step map is $E_{0,b}(x) = \frac{x}{1 + b x}$. -/
example : exactStep 0 1 1 = 1 / 2 := by norm_num [exactStep]

/-- The exact discretization of $x' = -x^2$ ($A = 0$, $b = 1$) on $[0, 1]$, applied to its solution
$1/(1 + t)$, gives the value $1/2$ at time $1$. -/
example : exactStep 0 1 1 = 1 / (1 + 1) := by
  have hd : ∀ t ∈ Ico (0 : ℝ) (0 + 1), HasDerivWithinAt (fun s : ℝ => 1 / (1 + s))
      ((fun s : ℝ => 1 / (1 + s)) t * (0 - 1 * (fun s : ℝ => 1 / (1 + s)) t)) (Ici t) t := by
    intro t ht
    have h1 : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).const_add 1) h1
    refine h.hasDerivWithinAt.congr_deriv ?_
    field_simp
  have hc : ContinuousOn (fun s : ℝ => 1 / (1 + s)) (Icc 0 (0 + 1)) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    linarith [ht.1]
  have := (exactStep_of_hasDerivWithinAt (A := 0) (b := 1) (n := 0) one_pos hc hd
    (by norm_num)).2
  norm_num at this ⊢
  linarith

/-- The constant solution $x \equiv 2$ of $x' = x\,(2 - x)$ is a fixed point of the one-step map. -/
example : exactStep 2 1 2 = 2 := by
  have hd : ∀ t ∈ Ico (0 : ℝ) (0 + 1), HasDerivWithinAt (fun _ : ℝ => (2 : ℝ))
      ((fun _ : ℝ => (2 : ℝ)) t * (2 - 1 * (fun _ : ℝ => (2 : ℝ)) t)) (Ici t) t := by
    intro t _
    simpa using hasDerivWithinAt_const t (Ici t) (2 : ℝ)
  have := (exactStep_of_hasDerivWithinAt (A := 2) (b := 1) (n := 0) one_pos continuousOn_const hd
    two_pos).2
  exact this.symm

/-- For $A = 1$ and $b = 2$ the positive fixed point is $1/2$, with multiplier $e^{-1}$. -/
example : exactStep 1 2 (1 / 2) = 1 / 2 ∧ HasDerivAt (exactStep 1 2) (exp (-1)) (1 / 2) := by
  obtain ⟨-, h1, h2, -⟩ := exactStep_fixedPoint (A := 1) (b := 2) one_pos two_pos
  exact ⟨h1, h2⟩

/-- For the frozen term $A(x) = 3 - x$ and $b = 1$, the positive equilibrium is $x^* = 3/2$, and
the diagonal Jacobian entry $e^{-3/2} - (1 - e^{-3/2})$ differs from $e^{-3/2}$. -/
example : HasDerivAt (fun y : ℝ => exactStep (3 - y) 1 y)
      (exp (-(3 - 3 / 2)) + (-1) * (1 - exp (-(3 - 3 / 2))) / 1) (3 / 2) ∧
    exp (-(3 - 3 / 2)) + (-1) * (1 - exp (-(3 - 3 / 2))) / 1 ≠ exp (-(3 - 3 / 2)) := by
  have hA : HasDerivAt (fun y : ℝ => 3 - y) (-1) (3 / 2) := by
    simpa using (hasDerivAt_id (3 / 2 : ℝ)).const_sub 3
  obtain ⟨h1, h2⟩ := hasDerivAt_exactStep_comp (A := fun y => 3 - y) one_pos (by norm_num) hA
    (by norm_num)
  exact ⟨h1, fun h => absurd (h2.1 h) (by norm_num)⟩

/-- Both roots of $\lambda^2 - \lambda/2 - 1/4$ lie in the open unit disk. -/
example : ∀ z : ℂ, z ^ 2 - ((1 / 2 : ℝ) : ℂ) * z - ((1 / 4 : ℝ) : ℂ) = 0 → ‖z‖ < 1 :=
  (roots_norm_lt_one_iff (1 / 2) (1 / 4)).2 (by norm_num [abs_of_pos])

/-- $\lambda^2 - \lambda$ has the root $1$, and $|p| < 1 - q$ fails for $p = 1$, $q = 0$. -/
example : ¬ ∀ z : ℂ, z ^ 2 - ((1 : ℝ) : ℂ) * z - ((0 : ℝ) : ℂ) = 0 → ‖z‖ < 1 := by
  rw [roots_norm_lt_one_iff]
  norm_num

end DomainsTest.Biology.Dynamics.LogisticPiecewiseConstant
