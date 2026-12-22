/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.AbelRuffini

open MathlibExt.Algebra.AbelRuffiniWanted Polynomial

example (z : ℂ) (hz : z ^ 4 = 2) : z ∈ solvableByRad ℚ ℂ := by
  apply (abel_ruffini 4 (by decide)).mpr (by decide) (X ^ 4 - C 2)
    (natDegree_X_pow_sub_C 2) z
  simp [hz]

example : ¬ (∀ p : ℚ[X], p.natDegree = 5 → ∀ x : ℂ, aeval x p = 0 →
    x ∈ solvableByRad ℚ ℂ) :=
  mt (abel_ruffini 5 (by decide)).mp (by decide)

example : ∃ p : ℚ[X], p.natDegree = 6 ∧ ∃ x : ℂ, aeval x p = 0 ∧
    x ∉ solvableByRad ℚ ℂ := by
  have h := mt (abel_ruffini 6 (by decide)).mp (show ¬ (6 : ℕ) ≤ 4 by decide)
  push Not at h
  exact h
