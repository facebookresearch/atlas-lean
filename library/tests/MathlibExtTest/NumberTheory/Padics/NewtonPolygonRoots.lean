/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.NewtonPolygonRoots

import Mathlib.NumberTheory.Padics.PadicNumbers
open Polynomial

-- A repeated root on the sphere contributes its multiplicity, not just one distinct point.
example [Fact (Nat.Prime 3)] : let f := (X - C (1 : ℚ_[3])) ^ 2
    IsGreatest {i : ℕ | ∀ j : ℕ, ‖f.coeff j‖ * (1 : ℝ) ^ j ≤ ‖f.coeff i‖ * (1 : ℝ) ^ i} 2 := by
  intro f
  have h := (newtonPolygon_root_counts f (pow_ne_zero 2 (X_sub_C_ne_zero _))
    ((Splits.X_sub_C _).pow 2) (r := 1) zero_lt_one).2.1
  have hr : f.roots = 2 • ({(1 : ℚ_[3])} : Multiset ℚ_[3]) := by
    rw [show f = (X - C (1 : ℚ_[3])) ^ 2 from rfl, roots_pow, roots_X_sub_C]
  have hs : Multiset.countP (fun z : ℚ_[3] ↦ ‖z‖ ≤ 1) {1} = 1 := by
    change Multiset.countP (fun z : ℚ_[3] ↦ ‖z‖ ≤ 1) (Multiset.cons 1 0) = 1
    rw [Multiset.countP_cons]; simp
  simpa only [hr, Multiset.countP_nsmul, hs, mul_one] using h
