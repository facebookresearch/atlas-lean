/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.UnitExtensionInvisibleKernelNaturality
public import MathlibExt.RingTheory.QuotientUnitSquareZeroIdealAction

/-!
# The actual quotient-unit action retains original semilinear ideal coefficients

Original unit lifts and the native reduction square transport
the quotient-unit ideal action. Native ring-map multiplication
retains the actual conjugation factors without centrality or flatness assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The actual original ideal coefficient retains unit conjugation.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original \(u\in R^\times\), \(a\in I\), the native coefficient map
satisfies \(f_I(uau^{-1})=f(u)f_I(a)f(u^{-1})\).
Original noncommutative ring factors and ideal elements are retained.

Source: derived here.
-/
theorem unitIdealConjugation_coefficient_naturality (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (u : Rˣ) (a : I) :
    idealCoefficientAddMap I J f h (unitIdealConjugation I u a) =
      unitIdealConjugation J (Units.map f.toMonoidHom u) (idealCoefficientAddMap I J f h a) := by
  apply Subtype.ext
  change f ((u.val * a.val) * u.inv) = (f u.val * f a.val) * f u.inv
  rw [f.map_mul, f.map_mul]

/-- **Original quotient-unit action is natural in the actual ideal coefficient map.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For zero original ideal products in \(I,J\), the exact native equation is
\(f_I(q\cdot a)=\bar f(q)\cdot f_I(a)\), for original quotient unit \(q\) and ideal element \(a\).
Actual unit lifts and lift independence prove the equation without an action-outcome premise.

Source: derived here.
-/
theorem quotientUnitIdealAction_coefficient_naturality (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (q : (R ⧸ I)ˣ) (a : I) :
    idealCoefficientAddMap I J f h (quotientUnitIdealAction I hI q a) =
      quotientUnitIdealAction J hJ (quotientUnitCoefficientMap I J f h q)
        (idealCoefficientAddMap I J f h a) := by
  obtain ⟨u, rfl⟩ := idealUnitReduction_surjective I (fun a ha => hI a ha a ha) q
  rw [quotientUnitIdealAction_reduction, ← unitReduction_coefficient_square,
    quotientUnitIdealAction_reduction]
  exact unitIdealConjugation_coefficient_naturality I J f h u a

/-- **The actual quotient action retains the original semilinear scalar coefficient value.**
Fix arbitrary rings \(R,S\), actual two-sided ideals \(I\subset R\),
\(J\subset S\), and an original ring map \(f:R\to S\) with
\(I\subset f^{-1}(J)\). All unit, quotient and ideal coefficient maps
retain original ring elements and noncommutative multiplication order.

For original \(r\in R\), \(a\in I\), and quotient unit \(q\), mapping
the original action on \(ra\) agrees with action on \(f(r)f_I(a)\) after native quotient transport.
No image-centrality assumption is used.

Source: derived here.
-/
theorem quotientUnitIdealAction_coefficient_smul (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (q : (R ⧸ I)ˣ) (r : R) (a : I) :
    idealCoefficientAddMap I J f h (quotientUnitIdealAction I hI q (r • a)) =
      quotientUnitIdealAction J hJ (quotientUnitCoefficientMap I J f h q)
        (f r • idealCoefficientAddMap I J f h a) := by
  rw [quotientUnitIdealAction_coefficient_naturality, idealCoefficientAddMap_smul]

end MathlibExt.UnitExtensionCoefficients
