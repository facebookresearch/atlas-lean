/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroCrossedUnitCoefficientDifference

/-!
# The original crossed unit difference is its actual invisible-kernel coefficient

Original congruent ring routes give two native unit images.
Their actual quotient-identity difference is the kernel unit
corresponding to the original crossed coefficient, with inverse laws retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The actual crossed difference is the original native invisible-kernel unit coefficient.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
square-zero target ideal \(J\), and original route congruence modulo \(J\).
All source units, target unit images and kernel coefficients are native original values.

For original \(x\in R^\times\), the actual kernel unit
\(u(x)v(x)^{-1}\) corresponds to \(\kappa(x)\in J\) under the native
square-zero ideal-to-kernel-unit equivalence. All original unit images and factors are retained.

Source: derived here.
-/
theorem crossedUnitDifference_kernel_equivalence (J : Ideal S) [J.IsTwoSided]
    (u v : R →+* S) (h : ∀ r : R, u r - v r ∈ J)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) (x : Rˣ) :
    squareZeroIdealKernelUnitsEquiv J hJ
      (Multiplicative.ofAdd (crossedUnitCoefficientDifference J u v h x)) =
      ⟨Units.map u.toMonoidHom x * (Units.map v.toMonoidHom x)⁻¹,
        crossedUnitCoefficientDifference_kernel_unit J u v h x⟩ := by
  apply Subtype.ext
  apply Units.ext
  change 1 + (crossedUnitCoefficientDifference J u v h x).val = u x.val * v x.inv
  rw [← crossedUnitCoefficientDifference_unit_discrepancy]
  noncomm_ring

/-- **The original crossed coefficient retains its actual inverse-unit law.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
square-zero target ideal \(J\), and original route congruence modulo \(J\).
All source units, target unit images and kernel coefficients are native original values.

For original \(x\), the native formula is
\(\kappa(x^{-1})=-v(x^{-1})\kappa(x)v(x)\),
derived from the actual crossed product and original unit inverse equations.

Source: derived here.
-/
theorem crossedUnitDifference_inverse (J : Ideal S) [J.IsTwoSided]
    (u v : R →+* S) (h : ∀ r : R, u r - v r ∈ J)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) (x : Rˣ) :
    (crossedUnitCoefficientDifference J u v h x⁻¹).val =
      -((v x.inv * (crossedUnitCoefficientDifference J u v h x).val) * v x.val) := by
  have hp := crossedUnitCoefficientDifference_mul J u v h hJ x⁻¹ x
  rw [inv_mul_cancel, crossedUnitCoefficientDifference_one] at hp
  change 0 = (crossedUnitCoefficientDifference J u v h x⁻¹).val +
    (v x.inv * (crossedUnitCoefficientDifference J u v h x).val) * v x.val at hp
  calc
    (crossedUnitCoefficientDifference J u v h x⁻¹).val =
        ((crossedUnitCoefficientDifference J u v h x⁻¹).val +
          (v x.inv * (crossedUnitCoefficientDifference J u v h x).val) * v x.val) -
            (v x.inv * (crossedUnitCoefficientDifference J u v h x).val) * v x.val := by
      noncomm_ring
    _ = -((v x.inv * (crossedUnitCoefficientDifference J u v h x).val) * v x.val) := by
      rw [← hp, zero_sub]

end MathlibExt.UnitExtensionCoefficients
