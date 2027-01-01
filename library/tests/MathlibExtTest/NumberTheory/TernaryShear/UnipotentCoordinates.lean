/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.UnipotentCoordinates

/-! # A shear preserves the full pencil of forms -/

open MathlibExt.NumberTheory.TernaryShear Matrix

example (t f : ℝ) (x : Vec) :
    value (J + E f) (U t *ᵥ x) = value (J + E f) x := by
  rw [← value_pull, pull_add, pull_E_U, show pull J (U t) = J from form_U t]

example (a b : ℝ) (g : Mat) : form (U a * U b * g) = form g := by
  rw [U_mul, form_U_mul]
