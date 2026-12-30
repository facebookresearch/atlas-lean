/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.Orientation

/-!
# Tests for the degree of homeomorphisms of the real coordinate space
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.GeometricVerdierDuality.Orientation

open MathlibExt.AlgebraicGeometry.GeometricVerdierDuality Set

/-- The degree of an involution has square one. -/
example {N : ℕ} (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) (hG : G * G = 1) : degree G ^ 2 = 1 := by
  rw [sq, ← map_mul, hG, map_one]

/-- Composition with a translation does not change the degree. -/
example {N : ℕ} (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) (v : Fin N → ℝ) :
    degree (Homeomorph.addRight v * G) = degree G := by
  rw [map_mul, degree_addRight, one_mul]

/-- Multiplication by `i` on `ℂ^d` has degree one. -/
example (d : ℕ) : degree (linearHomeo d
    (LinearEquiv.smulOfUnit (Units.mk0 Complex.I Complex.I_ne_zero))) = 1 :=
  degree_linearHomeo _

/-- The open unit square has no cohomology with compact supports in degree one. -/
example : Subsingleton (HcOn 1 (openBox (0 : Fin 2 → ℝ) 1)) :=
  hcOn_openBox_subsingleton (fun _ => zero_lt_one) (by decide)

/-- The cohomology with compact supports of the open unit square in degree two is
one-dimensional. -/
example : Nonempty (HcOn 2 (openBox (0 : Fin 2 → ℝ) 1) ≃ₗ[ℚ] ℚ) :=
  hcOn_openBox_equiv fun _ => zero_lt_one

end MathlibExtTest.AlgebraicGeometry.GeometricVerdierDuality.Orientation
