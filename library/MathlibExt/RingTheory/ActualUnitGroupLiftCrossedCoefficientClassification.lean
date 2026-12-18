/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ActualCrossedCoefficientUnitGroupLiftReconstruction

/-!
# Actual original unit-group lifts are classified by crossed ideal coefficients

Original unit maps with fixed quotient reduction yield actual crossed
coefficients. The native kernel equivalence reconstructs the original
lift and proves both inverse laws without an expected-isomorphism premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **An actual original unit lift retains its native kernel-difference unit.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Original unit-group maps and coefficient values
retain the native quotient reduction and original noncommutative conjugation order.

For original \(m,v:G\to R^\times\) with equal reductions, the native
coefficient-to-unit equivalence sends the actual coefficient back to
\(m(x)v(x)^{-1}\), retaining original unit images and inverse order.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_kernel_value (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ) (h : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (x : G) :
    (squareZeroIdealKernelUnitsEquiv I hI
      (Multiplicative.ofAdd (actualUnitLiftIdealCoefficient I hI m v h x))).val =
        m x * (v x)⁻¹ := by
  change ((squareZeroIdealKernelUnitsEquiv I hI)
    ((squareZeroIdealKernelUnitsEquiv I hI).symm
      (actualUnitLiftKernelDifference I m v h x))).val = _
  rw [(squareZeroIdealKernelUnitsEquiv I hI).apply_symm_apply]
  rfl

/-- **The actual original lift difference retains its coefficient value.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Original unit-group maps and coefficient values
retain the native quotient reduction and original noncommutative conjugation order.

The native ideal coefficient has original carrier
\((m(x)v(x)^{-1})-1\), with the actual source group and ring units retained.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_value (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ) (h : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (x : G) : (actualUnitLiftIdealCoefficient I hI m v h x).val = (m x * (v x)⁻¹).val - 1 :=
  squareZeroIdealKernelUnitsEquiv_inverse_value I hI (actualUnitLiftKernelDifference I m v h x)

/-- **The actual original unit-group lift coefficient kills the source identity.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Original unit-group maps and coefficient values
retain the native quotient reduction and original noncommutative conjugation order.

Since original \(m(1)=v(1)=1\), the native ideal coefficient
satisfies \(a(1)=0\), retaining the original group-map identity data.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_one (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ) (h : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) :
    actualUnitLiftIdealCoefficient I hI m v h 1 = 0 := by
  apply Subtype.ext
  rw [actualUnitLiftIdealCoefficient_value, m.map_one, v.map_one]
  simp

/-- **Actual original unit-group lifts yield the crossed coefficient product law.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Original unit-group maps and coefficient values
retain the native quotient reduction and original noncommutative conjugation order.

For original \(m,v\) with equal reductions, their native coefficient satisfies
\(a(xy)=a(x)+v(x)a(y)v(x)^{-1}\). The original kernel units multiply in this order,
and the native kernel equivalence retains their actual conjugation coefficients.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_crossed (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ) (h : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (x y : G) : actualUnitLiftIdealCoefficient I hI m v h (x * y) =
      actualUnitLiftIdealCoefficient I hI m v h x +
        unitIdealConjugation I (v x) (actualUnitLiftIdealCoefficient I hI m v h y) := by
  let a := actualUnitLiftIdealCoefficient I hI m v h
  change Multiplicative.ofAdd (a (x * y)) =
    Multiplicative.ofAdd (a x + unitIdealConjugation I (v x) (a y))
  apply (squareZeroIdealKernelUnitsEquiv I hI).injective
  apply Subtype.ext
  have hadd := congrArg Subtype.val ((squareZeroIdealKernelUnitsEquiv I hI).map_mul
    (Multiplicative.ofAdd (a x)) (Multiplicative.ofAdd (unitIdealConjugation I (v x) (a y))))
  change (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a (x * y)))).val =
    (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd
      (a x + unitIdealConjugation I (v x) (a y)))).val
  rw [hadd, squareZeroKernelUnits_conjugation_value]
  rw [actualUnitLiftIdealCoefficient_kernel_value, actualUnitLiftIdealCoefficient_kernel_value,
    actualUnitLiftIdealCoefficient_kernel_value]
  rw [m.map_mul, v.map_mul, mul_inv_rev]
  simp [mul_assoc]

/-- **The reconstructed actual lift retains its original crossed coefficients.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Original unit-group maps and coefficient values
retain the native quotient reduction and original noncommutative conjugation order.

For original \(a:G\to I\) satisfying the identity and crossed product laws,
the native coefficient extracted from the reconstructed \((1+a(x))v(x)\)
is exactly \(a(x)\), with original reduction and inverse data retained.

Source: derived here.
-/
theorem actualCrossedCoefficientUnitLift_coefficients (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (a : G → I) (h1 : a 1 = 0)
    (hmul : ∀ x y : G, a (x * y) = a x + unitIdealConjugation I (v x) (a y)) (x : G) :
    actualUnitLiftIdealCoefficient I hI (actualCrossedCoefficientUnitLift I hI v a h1 hmul) v
      (actualCrossedCoefficientUnitLift_reduction I hI v a h1 hmul) x = a x := by
  change Multiplicative.ofAdd (actualUnitLiftIdealCoefficient I hI
      (actualCrossedCoefficientUnitLift I hI v a h1 hmul) v
      (actualCrossedCoefficientUnitLift_reduction I hI v a h1 hmul) x) = Multiplicative.ofAdd (a x)
  apply (squareZeroIdealKernelUnitsEquiv I hI).injective
  apply Subtype.ext
  rw [actualUnitLiftIdealCoefficient_kernel_value]
  change ((squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a x))).val * v x) *
    (v x)⁻¹ = (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd (a x))).val
  simp [mul_assoc]

/-- **Original group lifts with fixed quotient reduction are classified by crossed coefficients.**
Fix an original group \(G\), arbitrary ring \(R\), and actual two-sided
square-zero ideal \(I\). Original unit-group maps and coefficient values
retain the native quotient reduction and original noncommutative conjugation order.

The actual equivalence sends original \(m\) to its native ideal coefficient
\(a(x)=(m(x)v(x)^{-1})-1\), and reconstructs \(m(x)=(1+a(x))v(x)\).
Both inverse laws are proved on original units, without a lift-outcome assumption.

Source: derived here.
-/
def actualUnitGroupLiftCrossedCoefficientEquiv (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (v : G →* Rˣ) :
    {m : G →* Rˣ // ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)} ≃
      {a : G → I // a 1 = 0 ∧ ∀ x y : G, a (x * y) = a x + unitIdealConjugation I (v x) (a y)} where
  toFun m := ⟨actualUnitLiftIdealCoefficient I hI m.val v m.property,
    actualUnitLiftIdealCoefficient_one I hI m.val v m.property,
    actualUnitLiftIdealCoefficient_crossed I hI m.val v m.property⟩
  invFun a := ⟨actualCrossedCoefficientUnitLift I hI v a.val a.property.1 a.property.2,
    actualCrossedCoefficientUnitLift_reduction I hI v a.val a.property.1 a.property.2⟩
  left_inv m := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact actualUnitLiftIdealCoefficient_recovers I hI m.val v m.property x
  right_inv a := by
    apply Subtype.ext
    funext x
    exact actualCrossedCoefficientUnitLift_coefficients I hI v a.val a.property.1 a.property.2 x

end MathlibExt.UnitGroupLiftReconstruction
