/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.CirclePolynomialObstruction

open Set Metric Complex Polynomial
open scoped ComplexConjugate

-- The sharp error is allowed, not merely approached.
example : ∃ p : ℂ[X], ∀ z ∈ sphere (0 : ℂ) 1, ‖conj z - p.eval z‖ ≤ 1 :=
  (exists_polynomial_approx_conj_on_circle_iff 1).mpr le_rfl

-- The zero polynomial realizes the minimum at every point of the circle.
example (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖conj z - (0 : ℂ[X]).eval z‖ = 1 := by
  simpa using (mem_sphere_zero_iff_norm.mp hz)

-- Even complex coefficients cannot attain an error of one half.
example : ¬ ∃ p : ℂ[X], ∀ z ∈ sphere (0 : ℂ) 1, ‖conj z - p.eval z‖ ≤ 1 / 2 :=
  fun h => (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2) ((exists_polynomial_approx_conj_on_circle_iff _).mp h)

-- A polynomial with nonreal coefficients still has zero integral, unlike conjugation.
example : (∮ z in C(0, 1), (C I * X + 1 : ℂ[X]).eval z) = 0 ∧
    (∮ z in C(0, 1), conj z) ≠ 0 :=
  ⟨circle_polynomial_nondensity_and_integrals.2.1 _, circle_polynomial_nondensity_and_integrals.2.2.1⟩

-- Non-density concerns polynomials in z alone; no conjugate powers are allowed.
example : ¬ Dense {f : C(sphere (0 : ℂ) 1, ℂ) | ∃ p : ℂ[X], ∀ z, f z = p.eval (z : ℂ)} :=
  circle_polynomial_nondensity_and_integrals.2.2.2
