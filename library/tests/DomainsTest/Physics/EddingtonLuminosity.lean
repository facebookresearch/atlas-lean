/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.EddingtonLuminosity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Tests for the Eddington luminosity criterion -/

open Real WantedExt.Physics

/-! ### A radiative star model at one radius -/

-- At `r = 1`, with `G = c = ρ = m = κ = 1` and luminosity `l = 2π`, the radiation pressure
-- `-s / 2` and the gas pressure `-s / 2` satisfy both gradient equations: the gas pressure
-- decreases, and the luminosity is below the Eddington value `4π`.
example : (2 * π : ℝ) < 4 * π * 1 * 1 * 1 / 1 := by
  have h := eddington_luminosity (G := 1) (c := 1) one_pos one_pos (fun s => -s / 2)
    (fun s => -s / 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2 * π) {1}
    (by
      rintro r rfl
      exact ⟨one_pos, one_pos, one_pos, one_pos, by fun_prop, by fun_prop⟩)
    (by
      rintro r rfl
      have : (fun s : ℝ => -s / 2 + -s / 2) = fun s => -s := by funext s; ring
      rw [this, deriv_neg'']
      norm_num)
    (by
      rintro r rfl
      simp only [deriv_div_const, deriv_neg'']
      field_simp [pi_ne_zero]
      norm_num)
  exact h.2 (by
    rintro r rfl
    simp only [deriv_div_const, deriv_neg'']
    norm_num) 1 rfl

/-! ### The comparison for a negative gravitational constant -/

-- With `G = -1`, outside the physical range, a gas pressure `s` and a constant radiation
-- pressure satisfy both equations at `r = 1` for `l = 0`; the gradient `1` is positive, and
-- indeed `l = 0` exceeds `4 π c G m / κ = -4π`.
example : (4 * π * 1 * (-1) * 1 / 1 : ℝ) < 0 := by
  have h := eddington_luminosity_at_radius (G := -1) (c := 1) (r := 1) (ρ := 1) (m := 1)
    (κ := 1) (l := 0) (Pgas := fun s => s) (Prad := fun _ => 0) one_pos one_pos one_pos one_pos
    (by fun_prop) (by fun_prop) (by simp) (by simp)
  exact h.2.2.1 (by simp)
