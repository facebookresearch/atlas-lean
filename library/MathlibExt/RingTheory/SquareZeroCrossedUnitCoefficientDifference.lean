/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroCoefficientQuotientRouteCongruence

/-!
# Original congruent coefficient routes have an actual crossed unit difference

The original difference multiplied by the second unit inverse
is the actual invisible coefficient between unit images. Its product
law retains the original target unit-conjugation order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The original congruent unit routes have their actual invisible difference coefficient.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
target ideal \(J\), and original route congruence modulo \(J\).
Source units and target conjugation factors retain their original noncommutative order.

For original \(x\in R^\times\), define
\(\kappa(x)=(u(x)-v(x))v(x^{-1})\in J\).
The actual ideal membership comes from original route congruence and right ideal absorption.

Source: derived here.
-/
def crossedUnitCoefficientDifference (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) (x : Rˣ) : J :=
  ⟨(u x.val - v x.val) * v x.inv, J.mul_mem_right _ (h x.val)⟩

/-- **The actual crossed unit difference retains original target coefficient values.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
target ideal \(J\), and original route congruence modulo \(J\).
Source units and target conjugation factors retain their original noncommutative order.

The native target ideal carrier is exactly
\((u(x)-v(x))v(x^{-1})\), with the original source unit and target inverse image retained.

Source: derived here.
-/
theorem crossedUnitCoefficientDifference_value (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) (x : Rˣ) :
    (crossedUnitCoefficientDifference J u v h x).val = (u x.val - v x.val) * v x.inv := rfl

/-- **The actual crossed difference kills the original unit identity.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
target ideal \(J\), and original route congruence modulo \(J\).
Source units and target conjugation factors retain their original noncommutative order.

The original unit identity has equal target coefficient images,
so \(\kappa(1)=0\) in the actual square-zero target ideal.

Source: derived here.
-/
theorem crossedUnitCoefficientDifference_one (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) : crossedUnitCoefficientDifference J u v h 1 = 0 := by
  apply Subtype.ext
  change (u 1 - v 1) * v 1 = 0
  rw [u.map_one, v.map_one, sub_self, zero_mul]

/-- **The actual crossed difference retains the original target unit conjugation law.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
target ideal \(J\), and original route congruence modulo \(J\).
Source units and target conjugation factors retain their original noncommutative order.

For original \(x,y\in R^\times\) and zero original products in \(J\),
the formula is \(\kappa(xy)=\kappa(x)+v(x)\kappa(y)v(x^{-1})\).
It follows from the actual ideal derivation product rule and native unit inverse order.

Source: derived here.
-/
theorem crossedUnitCoefficientDifference_mul (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) (x y : Rˣ) :
    (crossedUnitCoefficientDifference J u v h (x * y)).val =
      (crossedUnitCoefficientDifference J u v h x).val +
        (v x.val * (crossedUnitCoefficientDifference J u v h y).val) * v x.inv := by
  have hd := congruentRingCoefficientDifference_mul J u v h hJ x.val y.val
  have hy : v y.val * v y.inv = 1 := by rw [← v.map_mul, y.val_inv, v.map_one]
  change (u (x.val * y.val) - v (x.val * y.val)) * v (y.inv * x.inv) =
    (u x.val - v x.val) * v x.inv +
      (v x.val * ((u y.val - v y.val) * v y.inv)) * v x.inv
  change u (x.val * y.val) - v (x.val * y.val) =
    v x.val * (u y.val - v y.val) + (u x.val - v x.val) * v y.val at hd
  rw [hd, v.map_mul]
  calc
    (v x.val * (u y.val - v y.val) + (u x.val - v x.val) * v y.val) *
        (v y.inv * v x.inv) =
        (v x.val * ((u y.val - v y.val) * v y.inv)) * v x.inv +
          (u x.val - v x.val) * ((v y.val * v y.inv) * v x.inv) := by noncomm_ring
    _ = (u x.val - v x.val) * v x.inv +
        (v x.val * ((u y.val - v y.val) * v y.inv)) * v x.inv := by
      rw [hy, one_mul, add_comm]

/-- **The actual crossed difference is the original unit-image discrepancy minus identity.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
target ideal \(J\), and original route congruence modulo \(J\).
Source units and target conjugation factors retain their original noncommutative order.

For original \(x\), the native ring equation is
\(u(x)v(x^{-1})-1=\kappa(x)\), because the actual second unit image has its original inverse.

Source: derived here.
-/
theorem crossedUnitCoefficientDifference_unit_discrepancy
    (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) (x : Rˣ) :
    u x.val * v x.inv - 1 = (crossedUnitCoefficientDifference J u v h x).val := by
  have hv : v x.val * v x.inv = 1 := by rw [← v.map_mul, x.val_inv, v.map_one]
  change u x.val * v x.inv - 1 = (u x.val - v x.val) * v x.inv
  rw [sub_mul, hv]

/-- **The actual crossed coefficient determines the original invisible unit-image kernel.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
target ideal \(J\), and original route congruence modulo \(J\).
Source units and target conjugation factors retain their original noncommutative order.

The original unit \(u(x)v(x)^{-1}\) reduces to identity modulo \(J\),
since its difference from one is the actual \(\kappa(x)\in J\).
Both original unit images and native unit reduction are retained.

Source: derived here.
-/
theorem crossedUnitCoefficientDifference_kernel_unit
    (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (h : ∀ r : R, u r - v r ∈ J) (x : Rˣ) :
    idealUnitReduction J (Units.map u.toMonoidHom x * (Units.map v.toMonoidHom x)⁻¹) = 1 := by
  apply (idealUnitReduction_one_iff J _).mpr
  change u x.val * v x.inv - 1 ∈ J
  rw [crossedUnitCoefficientDifference_unit_discrepancy]
  exact (crossedUnitCoefficientDifference J u v h x).property

end MathlibExt.UnitExtensionCoefficients
