/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SquareZeroBoundaryQuotientUnitDetection
public import MathlibExtTest.Algebra.Homology.NoncommMatrixBoundaryInvisibleUnit
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The matrix coefficient2E12 computes a square-zero boundary ideal and nontrivial unit kernel

Twice the existing natural selected defect has original component2E12.
Its published actual square-zero coefficient computes the entire
native invisible ideal square, unit lifting and invisible-unit group.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.MatrixSquareZeroIdeal

open CategoryTheory CategoryTheory.Limits MathlibExt.SquareZeroBoundary
open MathlibExt.BoundaryObservation MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction MathlibExtTest.NoncommMatrixInvisible

local notation "P" => Multiplicative ℕ × Multiplicative ℕ
local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)

/-- **Twice the original natural selected defect is an actual two-action coefficient family.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

Let \(D_2=2D\), where the original \(D_X=\rho_X(g,1)-1\).
Native natural-transformation addition retains both original monoid actions and matrix modules.

Source: derived here.
-/
def scaledDefectFamily : 𝟭 (Action (ModuleCat.{0} S) P) ⟶ 𝟭 (Action (ModuleCat.{0} S) P) :=
  (2 : ℕ) • firstLoopActionDefectFamily g (fun m => mul_comm _ _)

/-- **The actual scaled family component is the original coefficient2E12.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

On the published original \(X\), one has \(D_2(X)=f\), where
\(f(x)=x(2E_{12})\). The existing original coefficient equation \(f=2D_X\) is reused.

Source: derived here.
-/
theorem scaledDefectFamily_component : scaledDefectFamily.app X = coefficient := by
  rw [scaledDefectFamily, two_nsmul]
  change firstLoopActionDefect g (fun m => mul_comm _ _) X +
    firstLoopActionDefect g (fun m => mul_comm _ _) X = coefficient
  simpa only [two_nsmul] using coefficient_eq_twice_defect.symm

/-- **The original scaled selected defect is square-zero.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

The published original \(f=2E_{12}\) satisfies \(f^2=0\).
The actual family component retains this same native action-morphism square-zero equation.

Source: derived here.
-/
theorem scaledDefectFamily_square_zero : scaledDefectFamily.app X ≫ scaledDefectFamily.app X = 0 :=
  by
    have hs := congrArg End.asHom MathlibExtTest.NoncommMatrixBoundaryUnit.alpha_square_zero
    change (MathlibExtTest.NoncommMatrixBoundaryUnit.alpha ^ 2).asHom =
      End.addEquiv (X := X) 0 at hs
    rw [pow_two, End.mul_asHom] at hs
    rw [scaledDefectFamily_component]
    simpa only [map_zero] using hs

/-- **The entire original matrix boundary ideal has zero products.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

The actual \(D_2(X)^2=0\) computes \(I_{D_2}I_{D_2}=0\),
on all original two-action endomorphisms, rather than assuming their boundary outcomes.

Source: derived here.
-/
theorem original_boundary_ideal_square_zero :
    boundaryInvisibleIdeal scaledDefectFamily X * boundaryInvisibleIdeal scaledDefectFamily X = ⊥ :=
  squareZero_boundaryInvisible_ideal_mul scaledDefectFamily X scaledDefectFamily_square_zero

/-- **Every original quotient unit lifts to an actual matrix action isomorphism.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

For original \(a\in\mathrm{End}(X)\), its actual \(I_{D_2}\)-quotient
class is a unit exactly when \(a.\mathrm{asHom}\) is an original native action isomorphism.

Source: derived here.
-/
theorem original_matrix_isIso_iff_quotient_unit (a : End X) :
    IsIso a.asHom ↔ IsUnit (Ideal.Quotient.mk (boundaryInvisibleIdeal scaledDefectFamily X) a) :=
  squareZero_boundary_isIso_iff_quotient_unit scaledDefectFamily X
    scaledDefectFamily_square_zero a

/-- **The original invisible coefficient remains a nonzero ideal element.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

The original \(a=\mathrm{End.of}(2E_{12})\) lies in \(I_{D_2}\)
by the native defect condition, and its published original coefficient is nonzero.

Source: derived here.
-/
def originalInvisibleElement : boundaryInvisibleIdeal scaledDefectFamily X :=
  ⟨MathlibExtTest.NoncommMatrixBoundaryUnit.alpha, by
    have h := originalDefect_mem_invisibleIdeal scaledDefectFamily X
    simpa only [scaledDefectFamily_component] using h⟩

/-- **The actual original ideal element is nonzero.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

The element's original endomorphism value is the published nonzero
coefficient2E12, so it is nonzero in the actual native ideal.

Source: derived here.
-/
theorem originalInvisibleElement_nonzero : originalInvisibleElement ≠ 0 := by
  intro h
  exact MathlibExtTest.NoncommMatrixBoundaryUnit.alpha_nonzero (congrArg Subtype.val h)

/-- **The computed invisible-unit kernel retains its original nontrivial coefficient.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

The actual group equivalence sends this original \(a\ne0\) to
\(1+a\) in the native reduction kernel, with both original monoid actions retained.

Source: derived here.
-/
def originalKernelUnit :
    (idealUnitReduction (boundaryInvisibleIdeal scaledDefectFamily X)).ker :=
  squareZero_boundaryInvisibleUnitsEquiv scaledDefectFamily X scaledDefectFamily_square_zero
    (Multiplicative.ofAdd originalInvisibleElement)

/-- **The actual invisible-kernel unit retains its original endomorphism value.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

The native value is exactly \(1+\mathrm{End.of}(2E_{12})\),
with its original matrix action coefficient and unit inverse retained.

Source: derived here.
-/
theorem originalKernelUnit_value : originalKernelUnit.val.val =
    1 + MathlibExtTest.NoncommMatrixBoundaryUnit.alpha := rfl

/-- **The actual invisible-unit kernel is nontrivial.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), natural first-loop defect, and original coefficient \(2E_{12}\).
All endomorphisms, boundary ideals, quotients and units retain their original native meaning.

The original kernel unit has value \(1+a\ne1\), because the retained
original invisible coefficient \(a\) is nonzero.

Source: derived here.
-/
theorem originalKernelUnit_nontrivial : originalKernelUnit ≠ 1 := by
  intro h
  have hv := congrArg (fun u : (idealUnitReduction
    (boundaryInvisibleIdeal scaledDefectFamily X)).ker => u.val.val) h
  have ha : MathlibExtTest.NoncommMatrixBoundaryUnit.alpha = 0 := by
    apply add_left_cancel (a := (1 : End X))
    simpa only [originalKernelUnit_value, add_zero] using hv
  exact MathlibExtTest.NoncommMatrixBoundaryUnit.alpha_nonzero ha

end MathlibExtTest.MatrixSquareZeroIdeal
