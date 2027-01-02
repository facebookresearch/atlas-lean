/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.LaxEntropyCondition
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for `MathlibExt.Analysis.PDE.ScalarConservationLaw.LaxEntropyCondition` and
`MathlibExt.Analysis.PDE.ScalarConservationLaw.OleinikECondition`.

* For the strictly convex flux $f(u) = e^u$, the Lax entropy condition holds exactly when
  $u_- > u_+$.
* For Burgers' flux $f(u) = u^2/2$, the jump from $1$ to $0$ satisfies the Lax entropy condition,
  and the jump from $0$ to $1$ does not.
* For the flux $f(u) = u^3$, which is not convex, the jump from $1$ to $0$ satisfies the oriented
  Oleinik E-condition, and the jump from $1$ to $-1$ does not.
* When $u_- = u_+$, the Lax entropy condition fails and the E-condition holds. -/

open MathlibExt.Analysis.PDE.ScalarConservationLaw

namespace MathlibExtTest.Analysis.PDE.LaxEntropyCondition

-- For the strictly convex flux `exp`, the Lax entropy condition holds exactly when `u₊ < u₋`.
example (uMinus uPlus : ℝ) : LaxEntropyCondition Real.exp uMinus uPlus ↔ uPlus < uMinus :=
  laxEntropyCondition_iff_lt Real.contDiff_exp
    (fun u => by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      exact Real.exp_pos u)
    uMinus uPlus

-- For Burgers' flux `u ↦ u ^ 2 / 2`, whose derivative is the identity, the jump from `1` to `0`
-- satisfies the Lax entropy condition.
example : LaxEntropyCondition (fun u : ℝ => u ^ 2 / 2) 1 0 := by
  have hd (x : ℝ) : deriv (fun u : ℝ => u ^ 2 / 2) x = x := by
    rw [((hasDerivAt_pow 2 x).div_const 2).deriv]
    ring
  norm_num [LaxEntropyCondition, hd]

-- For Burgers' flux, the jump from `0` to `1` does not.
example : ¬ LaxEntropyCondition (fun u : ℝ => u ^ 2 / 2) 0 1 := by
  have hd (x : ℝ) : deriv (fun u : ℝ => u ^ 2 / 2) x = x := by
    rw [((hasDerivAt_pow 2 x).div_const 2).deriv]
    ring
  norm_num [LaxEntropyCondition, hd]

-- For the flux `u ↦ u ^ 3`, the jump from `1` to `0` satisfies the E-condition.
example : OleinikECondition (fun u : ℝ => u ^ 3) 1 0 := by
  rw [oleinikECondition_iff_le_chord (by norm_num)]
  intro u h0 h1
  norm_num
  nlinarith [mul_pos (mul_pos h0 (sub_pos.mpr h1)) (by linarith : (0 : ℝ) < 1 + u)]

-- For the flux `u ↦ u ^ 3`, the jump from `1` to `-1` does not: the point `-1/2` lies above
-- the chord.
example : ¬ OleinikECondition (fun u : ℝ => u ^ 3) 1 (-1) := by
  rw [oleinikECondition_iff_le_chord (by norm_num)]
  intro H
  have h := H (-1 / 2) (by norm_num) (by norm_num)
  norm_num at h

-- When `u₋ = u₊`, the Lax entropy condition fails.
example (f : ℝ → ℝ) (a : ℝ) : ¬ LaxEntropyCondition f a a := by
  simp only [LaxEntropyCondition, sub_self, div_zero]
  intro h
  exact lt_irrefl _ (h.1.trans h.2)

-- When `u₋ = u₊`, the E-condition holds.
example (f : ℝ → ℝ) (a : ℝ) : OleinikECondition f a a := by
  simp only [OleinikECondition, min_self, max_self]
  intro u h1 h2
  exact absurd (h1.trans h2) (lt_irrefl a)

end MathlibExtTest.Analysis.PDE.LaxEntropyCondition
