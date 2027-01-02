/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.EnergyBalanceSaddleNode
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Saddle-node bifurcation checks

Consumers of `PhyslibExt.EarthScience.EnergyBalanceSaddleNode`: the bounded albedo
`α T = 1 / 2 - sin T / 4`, with values in `[1 / 4, 3 / 4]`, and `C = 1`, `B = √3`,
`A = 5 - √3 * π / 6` has a fold at `(Tc, Qc) = (π / 6, 8)`, where `α' (π / 6) = -√3 / 8` and
`α'' (π / 6) = 1 / 8`.

## i. Overview

An elaboration check, not a new result: the hypotheses are discharged for this albedo and the
conclusion gives the curvature `φ'' (π / 6) = 8 * (1 / 8) / (5 / 8) = 8 / 5` of the equilibrium
curve, so the two equilibria appear above `Q = 8`.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. A bounded albedo
-/

namespace EarthScience

/-! ## A. A bounded albedo -/

private theorem deriv_sinAlbedo :
    deriv (fun T : ℝ => 1 / 2 - Real.sin T / 4) = fun T => -(Real.cos T / 4) := by
  funext T
  have h : HasDerivAt (fun T : ℝ => 1 / 2 - Real.sin T / 4) (-(Real.cos T / 4)) T := by
    have := HasDerivAt.sub (hasDerivAt_const T (1 / 2 : ℝ))
      (HasDerivAt.div_const (Real.hasDerivAt_sin T) 4)
    convert this using 1
    ring
  exact h.deriv

private theorem iteratedDeriv_sinAlbedo (T : ℝ) :
    iteratedDeriv 2 (fun T : ℝ => 1 / 2 - Real.sin T / 4) T = Real.sin T / 4 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_sinAlbedo]
  have h : HasDerivAt (fun T : ℝ => -(Real.cos T / 4)) (Real.sin T / 4) T := by
    have := HasDerivAt.neg (HasDerivAt.div_const (Real.hasDerivAt_cos T) 4)
    convert this using 1
    ring
  exact h.deriv

example : ∃ δ > (0 : ℝ), ∃ φ : ℝ → ℝ,
    φ (Real.pi / 6) = 8 ∧ deriv φ (Real.pi / 6) = 0 ∧ iteratedDeriv 2 φ (Real.pi / 6) = 8 / 5 := by
  have hs3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs3' : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨δ, hδ, φ, -, -, -, hφc, hφ'c, hφ''c, -⟩ :=
    smooth_ebm_saddle_node_bifurcation (C := 1) (A := 5 - Real.sqrt 3 * Real.pi / 6)
      (B := Real.sqrt 3) (α := fun T : ℝ => 1 / 2 - Real.sin T / 4) (Tc := Real.pi / 6)
      (Qc := 8) one_pos
      (by nlinarith [Real.pi_le_four, Real.pi_pos]) hs3' (by fun_prop)
      (fun T => ⟨by linarith [Real.sin_le_one T], by linarith [Real.neg_one_le_sin T]⟩)
      (by norm_num)
      (by rw [Real.sin_pi_div_six]; ring)
      (by rw [deriv_sinAlbedo]; beta_reduce; rw [Real.cos_pi_div_six]; ring)
      (by rw [iteratedDeriv_sinAlbedo, Real.sin_pi_div_six]; norm_num)
  refine ⟨δ, hδ, φ, hφc, hφ'c, ?_⟩
  rw [hφ''c, iteratedDeriv_sinAlbedo, Real.sin_pi_div_six]
  norm_num

end EarthScience
