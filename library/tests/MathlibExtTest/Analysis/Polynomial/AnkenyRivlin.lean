/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.AnkenyRivlin
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.NormNum

namespace AnkenyRivlinTest
open Polynomial Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma linear_radius (r : ℝ) (hr : 0 ≤ r) :
    ‖((X + C (2 : ℂ)).comp (C (r : ℂ) * X)).toAddCircle‖ = r + 2 := by
  let p : ℂ[X] := (X + C (2 : ℂ)).comp (C (r : ℂ) * X)
  have at_x (x : AddCircle (2 * π)) : p.toAddCircle x = (r : ℂ) * (x.toCircle : ℂ) + 2 := by
    simp [p, toAddCircle]
  change ‖p.toAddCircle‖ = _; apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x; rw [at_x]
    simpa [norm_mul, abs_of_nonneg hr] using norm_add_le ((r : ℂ) * (x.toCircle : ℂ)) 2
  · have h := p.toAddCircle.norm_coe_le_norm (0 : AddCircle (2 * π))
    rw [at_x, AddCircle.toCircle_zero, Circle.coe_one, mul_one] at h
    change ‖(r : ℂ) + ((2 : ℝ) : ℂ)‖ ≤ _ at h
    rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at h

-- At R=3 the polynomial z+2 gives the strict inequality 5 < 6.
example : let p : ℂ[X] := X + C 2
    ‖(p.comp (C 3 * X)).toAddCircle‖ < ((3 : ℝ) ^ p.natDegree + 1) / 2 * ‖p.toAddCircle‖ := by
  have h := linear_radius 1 zero_le_one
  have j := linear_radius 3 (by norm_num)
  norm_num only [Complex.ofReal_one, C_1, one_mul, comp_X] at h
  dsimp only; rw [natDegree_X_add_C, h]; norm_num at j ⊢; linarith

-- A cubic with unit-circle zeros attains the bound; zero-free means zero-free in the open disk.
example : let p : ℂ[X] := X ^ 3 + 1
    (∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0) ∧ ‖p.toAddCircle‖ = 2 ∧
      ‖(p.comp (C 2 * X)).toAddCircle‖ = 9 := by
  simpa [show (2 : ℝ) ^ 3 + 1 = 9 by norm_num] using
    ankeny_rivlin_sharp 3 (by decide) (R := 2) (by norm_num)

-- R=1 gives equality even for a nonzero constant.
example : ‖((C Complex.I).comp (C (1 : ℂ) * X)).toAddCircle‖ ≤
    ((1 : ℝ) ^ (C Complex.I).natDegree + 1) / 2 * ‖(C Complex.I).toAddCircle‖ :=
  ankeny_rivlin _ (fun _ _ ↦ by simp) (R := 1) le_rfl

end AnkenyRivlinTest
