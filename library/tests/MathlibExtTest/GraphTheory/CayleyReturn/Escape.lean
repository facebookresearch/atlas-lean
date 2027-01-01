/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Escape

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise

-- With the smallest starting scale and ratio the inequality excludes zero energy.
example {G : Type*} [Group G] [DecidableEq G] {S : Finset G} (hs : Steps (insert 1 S))
    (hv : ∀ i : ℕ, (1 * 2 ^ i) ^ 30 ≤ ((insert 1 S) ^ ((1 * 2 ^ i) ^ 12)).card)
    (h : ∀ B, energy S B point ≤ 0) : False := by
  have hp := mass_point (G := G) (A := {1}) (by simp)
  have he := energy_lower (T := 1) (u := 2) hs le_rfl le_rfl hv hp.outside (by simp [point])
    (fun x ↦ (le_abs_self _).trans (hp.bound x)) h
  rw [mul_zero] at he
  exact not_le_of_gt zero_lt_one he
