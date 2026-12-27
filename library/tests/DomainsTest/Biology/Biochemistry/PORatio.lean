/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.PORatio
import Mathlib.Tactic.NormNum

/-! # Checks for the mitochondrial P/O ratio -/

open Domains.Biology.Biochemistry

example (o : {x : ℝ // 0 < x}) : poRatio 0 o = 0 := by
  simp [poRatio]

-- Five moles of ATP per mole of O₂ give a nonintegral yield per oxygen atom.
example : poRatio 5 ⟨2, by norm_num⟩ = 5 / 2 := by
  norm_num [poRatio]

example : ¬ ∃ z : ℤ, poRatio 5 ⟨2, by norm_num⟩ = (z : ℝ) := by
  rintro ⟨z, hz⟩
  norm_num [poRatio] at hz
  have h : (5 : ℝ) = z * 2 := (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hz
  have : (5 : ℤ) = z * 2 := by exact_mod_cast h
  omega

example : poRatio 3 ⟨2, by norm_num⟩ = 3 / 2 := by
  norm_num [poRatio]

example : (5 : ℝ) / 1 = 2 * poRatio 5 ⟨2, by norm_num⟩ ∧
    (5 : ℝ) / 2 = poRatio 5 ⟨2, by norm_num⟩ := by
  obtain ⟨_, _, _, perMolecule, perDonor⟩ :=
    poRatio_spec 5 ⟨2, by norm_num⟩ (m := 1) (e := 4) (by norm_num) (by norm_num)
  exact ⟨perMolecule, perDonor 2 (by norm_num)⟩
