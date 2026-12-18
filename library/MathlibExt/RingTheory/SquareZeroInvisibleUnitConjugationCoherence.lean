/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroIdealInvisibleUnitKernel
public import MathlibExt.RingTheory.QuotientUnitSquareZeroIdealAction

/-!
# Original invisible units retain coefficient conjugation through the actual kernel equivalence

The original coefficient-to-unit equivalence carries actual unit
conjugation to its additive ideal action. Its invisible-unit kernel
is commutative, while the quotient unit action can remain nontrivial.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **The actual invisible-unit equivalence retains original unit conjugation.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All unit and coefficient actions
retain the native reduction kernel and original ring representatives.

For original \(u\in R^\times\), \(a\in I\), and zero original ideal products,
the native coefficient equivalence carries \(uau^{-1}\) to
\(u(1+a)u^{-1}\). Both original ring units and noncommutative coefficient order remain.

Source: derived here.
-/
theorem squareZeroKernelUnits_conjugation_value
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (u : Rˣ) (a : I) :
    (squareZeroIdealKernelUnitsEquiv I hI
      (Multiplicative.ofAdd (unitIdealConjugation I u a))).val =
      u * (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd a)).val * u⁻¹ := by
  apply Units.ext
  change 1 + (u.val * a.val) * u.inv = (u.val * (1 + a.val)) * u.inv
  rw [mul_add, mul_one, add_mul, u.val_inv]

/-- **The actual invisible-unit kernel is commutative on original units.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All unit and coefficient actions
retain the native reduction kernel and original ring representatives.

For original \(u,v\) in the native unit-reduction kernel, their coefficient
preimages lie in the original additive ideal. Native coefficient addition is commutative,
so the actual kernel products satisfy \(uv=vu\).

Source: derived here.
-/
theorem squareZeroKernelUnits_commute
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (u v : (idealUnitReduction I).ker) : u * v = v * u := by
  obtain ⟨a, rfl⟩ := (squareZeroIdealKernelUnitsEquiv I hI).surjective u
  obtain ⟨b, rfl⟩ := (squareZeroIdealKernelUnitsEquiv I hI).surjective v
  rw [← map_mul, mul_comm, map_mul]

/-- **The actual quotient-unit ideal action retains original invisible-unit conjugation.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All unit and coefficient actions
retain the native reduction kernel and original ring representatives.

For the native reduction of original \(u\), its coefficient action on \(a\)
maps under the kernel equivalence to the original conjugate \(u(1+a)u^{-1}\).
The result is independent of the original lift by the actual quotient-unit action.

Source: derived here.
-/
theorem squareZeroKernelUnits_quotient_action_value
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (u : Rˣ) (a : I) :
    (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd
      (quotientUnitIdealAction I hI (idealUnitReduction I u) a))).val =
      u * (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd a)).val * u⁻¹ := by
  rw [quotientUnitIdealAction_reduction]
  exact squareZeroKernelUnits_conjugation_value I hI u a

end MathlibExt.SquareZeroBoundary
