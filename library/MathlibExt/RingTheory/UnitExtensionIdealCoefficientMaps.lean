/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroIdealInvisibleUnitKernel

/-!
# Original ring coefficients induce actual semilinear ideal and quotient-unit maps

The original ideal inclusion gives the native quotient ring map
and an actual additive ideal coefficient. Its scalar equation is
the original ring-map multiplication law, without centrality assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The original ring map gives an actual additive ideal coefficient.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For \(a\in I\), the original inclusion gives \(f(a)\in J\).
The actual coefficient map sends \(a\mapsto f(a)\), with native zero and addition laws.

Source: derived here.
-/
def idealCoefficientAddMap (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (h : I ≤ J.comap f) : I →+ J where
  toFun a := ⟨f a.val, h a.property⟩
  map_zero' := by apply Subtype.ext; exact f.map_zero
  map_add' a b := by apply Subtype.ext; exact f.map_add a.val b.val

/-- **The actual ideal coefficient retains its original ring value.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original \(a\in I\), the target ideal subtype has carrier exactly
\(f(a)\in S\), with its original membership witness retained.

Source: derived here.
-/
theorem idealCoefficientAddMap_value (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (h : I ≤ J.comap f) (a : I) : (idealCoefficientAddMap I J f h a).val = f a.val := rfl

/-- **The actual ideal coefficient is semilinear in the original ring map.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original \(r\in R\), \(a\in I\), one has
\(f_I(ra)=f(r)f_I(a)\) in the actual target ideal.
No central-image or Functor.Linear premise is used.

Source: derived here.
-/
theorem idealCoefficientAddMap_smul (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (h : I ≤ J.comap f) (r : R) (a : I) :
    idealCoefficientAddMap I J f h (r • a) = f r • idealCoefficientAddMap I J f h a := by
  apply Subtype.ext
  exact f.map_mul r a.val

/-- **The original coefficient ring map gives its actual native quotient-unit map.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

The native ideal quotient ring map \(\bar f:R/I\to S/J\) induces
the actual group map on original quotient units, with original values and inverses retained.

Source: derived here.
-/
def quotientUnitCoefficientMap (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) : (R ⧸ I)ˣ →* (S ⧸ J)ˣ :=
  Units.map (Ideal.quotientMap J f h).toMonoidHom

/-- **Actual original unit reduction commutes with the coefficient ring map.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original \(u\in R^\times\), reducing the native mapped unit
equals mapping its original reduction through \(\bar f\).
Both original unit representatives and the original quotient maps are retained.

Source: derived here.
-/
theorem unitReduction_coefficient_square (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (u : Rˣ) :
    idealUnitReduction J (Units.map f.toMonoidHom u) =
      quotientUnitCoefficientMap I J f h (idealUnitReduction I u) := by
  apply Units.ext
  change Ideal.Quotient.mk J (f u.val) =
    Ideal.quotientMap J f h (Ideal.Quotient.mk I u.val)
  exact Ideal.quotientMap_mk.symm

end MathlibExt.UnitExtensionCoefficients
