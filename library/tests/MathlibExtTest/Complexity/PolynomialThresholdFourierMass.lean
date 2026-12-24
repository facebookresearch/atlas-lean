/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PolynomialThresholdFourierMass
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p f : BoolCube n → ℝ) (h : MultilinearDegreeLE n p 2)
    (v : (𝔼 x, p x ^ 2) = 1) (s : ∀ x, f x = 1 ∨ f x = -1)
    (a : ∀ x, p x ≠ 0 → (f x = 1 ↔ 0 < p x)) :
    Real.exp (-4) ≤ ∑ S with boolFourierCoeff n p S ≠ 0, boolFourierCoeff n f S ^ 2 := by
  have H := ptf_fourier_mass_on_support_ge p f h v s a
  norm_num at H
  exact H
