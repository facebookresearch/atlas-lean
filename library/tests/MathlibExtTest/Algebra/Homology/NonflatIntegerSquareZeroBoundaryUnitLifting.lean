/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NoncommMatrixSquareZeroBoundaryIdeal
public import MathlibExtTest.Algebra.Homology.NonflatScalarBoundaryInvisibleUnit

/-!
# The nonflat integral action has a computed square-zero ideal and actual quotient-unit lifting

Twice the original restricted natural defect has componentH(2E12).
Its native square-zero equation computes all original invisible-ideal
products and unit lifting, despite genuine tensor monicity failure on the same module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatSquareZeroIdeal

open CategoryTheory CategoryTheory.Limits MathlibExt.SquareZeroBoundary
open MathlibExt.BoundaryObservation MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction MathlibExtTest.NonflatScalarInvisible

local notation "P" => Multiplicative ℕ × Multiplicative ℕ
local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "V" => (H.obj X).V

/-- **The original restricted scaled defect is an actual integral natural family.**
Use the original integer restriction \(H(X)\) of the published
\(M_2(\mathbb Z/4)\) two-action module and its actual coefficient \(H(2E_{12})\).
All integral carriers, natural defects, boundary quotients and nonflat controls are original.

Let \(D_{2,\mathbb Z}=2D_{\mathbb Z}\) on original integral product-action
modules, using the existing selected natural defect and native addition.

Source: derived here.
-/
def restrictedScaledFamily :
    𝟭 (Action (ModuleCat.{0} ℤ) P) ⟶ 𝟭 (Action (ModuleCat.{0} ℤ) P) :=
  (2 : ℕ) • firstLoopActionDefectFamily g (fun m => mul_comm _ _)

/-- **The actual restricted scaled component is the original restricted coefficient.**
Use the original integer restriction \(H(X)\) of the published
\(M_2(\mathbb Z/4)\) two-action module and its actual coefficient \(H(2E_{12})\).
All integral carriers, natural defects, boundary quotients and nonflat controls are original.

The published actual scalar restriction retains \(H(f)=H(d)+H(d)\).
Its original defect equality gives \(D_{2,\mathbb Z}(H(X))=H(2E_{12})\).

Source: derived here.
-/
theorem restrictedScaledFamily_component : restrictedScaledFamily.app (H.obj X) =
    H.map coefficient := by
  rw [restrictedScaledFamily, two_nsmul]
  change firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X) +
    firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X) = H.map coefficient
  have hd := scalarActionRestriction_defect φ g (fun m => mul_comm _ _) X
  simpa only [hd] using restricted_coefficient_sum.symm

/-- **The actual restricted selected coefficient is square-zero.**
Use the original integer restriction \(H(X)\) of the published
\(M_2(\mathbb Z/4)\) two-action module and its actual coefficient \(H(2E_{12})\).
All integral carriers, natural defects, boundary quotients and nonflat controls are original.

Actual native functor composition and map-zero retain the original
\((2E_{12})^2=0\) equation on the original restricted integral action object.

Source: derived here.
-/
theorem restrictedScaledFamily_square_zero :
    restrictedScaledFamily.app (H.obj X) ≫ restrictedScaledFamily.app (H.obj X) = 0 := by
  have hc : coefficient ≫ coefficient = 0 := by
    have h := MathlibExtTest.MatrixSquareZeroIdeal.scaledDefectFamily_square_zero
    simpa only [MathlibExtTest.MatrixSquareZeroIdeal.scaledDefectFamily_component] using h
  rw [restrictedScaledFamily_component, ← Functor.map_comp, hc, Functor.map_zero]

/-- **All original restricted invisible-ideal products are zero.**
Use the original integer restriction \(H(X)\) of the published
\(M_2(\mathbb Z/4)\) two-action module and its actual coefficient \(H(2E_{12})\).
All integral carriers, natural defects, boundary quotients and nonflat controls are original.

The actual integral family component is square-zero, so its native
invisible ideal is square-zero even on all original integral-linear action endomorphisms.
No scalar fullness or flatness is assumed.

Source: derived here.
-/
theorem restricted_boundary_ideal_square_zero :
    boundaryInvisibleIdeal restrictedScaledFamily (H.obj X) *
      boundaryInvisibleIdeal restrictedScaledFamily (H.obj X) = ⊥ :=
  squareZero_boundaryInvisible_ideal_mul restrictedScaledFamily (H.obj X)
    restrictedScaledFamily_square_zero

/-- **Original integral quotient units lift to actual action isomorphisms.**
Use the original integer restriction \(H(X)\) of the published
\(M_2(\mathbb Z/4)\) two-action module and its actual coefficient \(H(2E_{12})\).
All integral carriers, natural defects, boundary quotients and nonflat controls are original.

For any original \(a\in\mathrm{End}(H(X))\), its actual boundary quotient
class is a unit exactly when the original native action coefficient is an isomorphism.

Source: derived here.
-/
theorem restricted_isIso_iff_quotient_unit (a : End (H.obj X)) :
    IsIso a.asHom ↔
      IsUnit (Ideal.Quotient.mk (boundaryInvisibleIdeal restrictedScaledFamily (H.obj X)) a) :=
  squareZero_boundary_isIso_iff_quotient_unit restrictedScaledFamily (H.obj X)
    restrictedScaledFamily_square_zero a

/-- **Actual integral unit reduction is surjective.**
Use the original integer restriction \(H(X)\) of the published
\(M_2(\mathbb Z/4)\) two-action module and its actual coefficient \(H(2E_{12})\).
All integral carriers, natural defects, boundary quotients and nonflat controls are original.

Every original boundary quotient unit comes from an actual original
endomorphism unit on \(H(X)\), with both original monoid actions retained.

Source: derived here.
-/
theorem restricted_unitReduction_surjective :
    Function.Surjective (idealUnitReduction
      (boundaryInvisibleIdeal restrictedScaledFamily (H.obj X))) :=
  squareZero_boundaryUnitReduction_surjective restrictedScaledFamily (H.obj X)
    restrictedScaledFamily_square_zero

/-- **The computed unit lifting coexists with genuine original nonflat tensor failure.**
Use the original integer restriction \(H(X)\) of the published
\(M_2(\mathbb Z/4)\) two-action module and its actual coefficient \(H(2E_{12})\).
All integral carriers, natural defects, boundary quotients and nonflat controls are original.

Integer multiplication by four is injective, while tensoring that
original map with \(V=(H(X)).V\) is not. The same original module has computed
square-zero invisible ideal and surjective actual boundary-unit reduction.

Source: derived here.
-/
theorem original_nonflat_squareZero_unit_control :
    Function.Injective ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor V) ∧
      Function.Surjective (idealUnitReduction
        (boundaryInvisibleIdeal restrictedScaledFamily (H.obj X))) :=
  ⟨integer_four_injective, integer_four_tensor_not_injective, restricted_unitReduction_surjective⟩

end MathlibExtTest.NonflatSquareZeroIdeal
