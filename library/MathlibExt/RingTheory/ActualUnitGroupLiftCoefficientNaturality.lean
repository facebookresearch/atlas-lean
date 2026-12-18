/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ActualUnitGroupLiftCrossedCoefficientClassification
public import MathlibExt.RingTheory.UnitExtensionInvisibleKernelNaturality

/-!
# Actual ring coefficients retain original crossed unit-group lift reconstruction

Original crossed ideal coefficients and unit lifts map through the
native unit extension and retain reconstructed units, reductions and
recovered ideal coefficients without an expected-map premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {G : Type uG} [Group G] {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The original ring coefficient maps the original base unit-group representation.**
Fix an original group \(G\), arbitrary rings \(R,S\), actual two-sided
square-zero ideals \(I,J\), and original coefficient map \(f:R\to S\)
with \(I\subset f^{-1}(J)\). All unit and ideal values retain original noncommutative order.

For original \(f:R\to S\), \(v:G\to R^\times\), the actual target
base unit map is \(\mathrm{Units}(f)\circ v\), retaining original unit values and inverses.

Source: derived here.
-/
def mappedUnitGroupBase (f : R →+* S) (v : G →* Rˣ) : G →* Sˣ :=
  (Units.map f.toMonoidHom).comp v

/-- **The actual ring coefficient maps original crossed ideal coefficients.**
Fix an original group \(G\), arbitrary rings \(R,S\), actual two-sided
square-zero ideals \(I,J\), and original coefficient map \(f:R\to S\)
with \(I\subset f^{-1}(J)\). All unit and ideal values retain original noncommutative order.

For original \(a:G\to I\), the actual target coefficient is
\(a_f(x)=f_I(a(x))\in J\), with original ideal membership and scalar values retained.

Source: derived here.
-/
def mappedUnitCrossedCoefficients (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (h : I ≤ J.comap f) (a : G → I) : G → J := fun x => idealCoefficientAddMap I J f h (a x)

/-- **The actual mapped crossed coefficient retains the original identity law.**
Fix an original group \(G\), arbitrary rings \(R,S\), actual two-sided
square-zero ideals \(I,J\), and original coefficient map \(f:R\to S\)
with \(I\subset f^{-1}(J)\). All unit and ideal values retain original noncommutative order.

If original \(a(1)=0\), the actual additive ideal map gives
\(a_f(1)=0\), with the original group identity and target coefficient retained.

Source: derived here.
-/
theorem mappedUnitCrossedCoefficients_one (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (h : I ≤ J.comap f) (a : G → I) (h1 : a 1 = 0) :
    mappedUnitCrossedCoefficients I J f h a 1 = 0 := by
  change idealCoefficientAddMap I J f h (a 1) = 0
  rw [h1, map_zero]

/-- **The actual coefficient map retains the original crossed conjugation product law.**
Fix an original group \(G\), arbitrary rings \(R,S\), actual two-sided
square-zero ideals \(I,J\), and original coefficient map \(f:R\to S\)
with \(I\subset f^{-1}(J)\). All unit and ideal values retain original noncommutative order.

For original \(a(xy)=a(x)+v(x)a(y)v(x)^{-1}\), the native mapped
coefficient satisfies the same law with \(v_f\), by the actual ideal map's
addition and unit-conjugation naturality, without a crossed-law outcome premise.

Source: derived here.
-/
theorem mappedUnitCrossedCoefficients_mul (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (v : G →* Rˣ) (a : G → I)
    (hmul : ∀ x y : G, a (x * y) = a x + unitIdealConjugation I (v x) (a y)) (x y : G) :
    mappedUnitCrossedCoefficients I J f h a (x * y) =
      mappedUnitCrossedCoefficients I J f h a x + unitIdealConjugation J
        (mappedUnitGroupBase f v x) (mappedUnitCrossedCoefficients I J f h a y) := by
  change idealCoefficientAddMap I J f h (a (x * y)) =
    idealCoefficientAddMap I J f h (a x) + unitIdealConjugation J
      (Units.map f.toMonoidHom (v x)) (idealCoefficientAddMap I J f h (a y))
  rw [hmul, map_add, unitIdealConjugation_coefficient_naturality]

/-- **Actual original unit-group lift reconstruction is natural in ring coefficients.**
Fix an original group \(G\), arbitrary rings \(R,S\), actual two-sided
square-zero ideals \(I,J\), and original coefficient map \(f:R\to S\)
with \(I\subset f^{-1}(J)\). All unit and ideal values retain original noncommutative order.

For original square-zero ideal products, the native coefficient image
of \(m_a(x)=(1+a(x))v(x)\) equals reconstruction from the actual mapped
crossed coefficients \(a_f\) and base unit map \(v_f\).
Original coefficient values, native kernel units and multiplication order are retained.

Source: derived here.
-/
theorem actualCrossedCoefficientUnitLift_naturality (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (v : G →* Rˣ) (a : G → I) (h1 : a 1 = 0)
    (hmul : ∀ x y : G, a (x * y) = a x + unitIdealConjugation I (v x) (a y)) :
    (Units.map f.toMonoidHom).comp (actualCrossedCoefficientUnitLift I hI v a h1 hmul) =
      actualCrossedCoefficientUnitLift J hJ (mappedUnitGroupBase f v)
        (mappedUnitCrossedCoefficients I J f h a)
        (mappedUnitCrossedCoefficients_one I J f h a h1)
        (mappedUnitCrossedCoefficients_mul I J f h v a hmul) := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change f ((1 + (a x).val) * (v x).val) = (1 + f (a x).val) * f (v x).val
  rw [f.map_mul, f.map_add, f.map_one]

/-- **Actual coefficient maps retain equality of original unit-lift reductions.**
Fix an original group \(G\), arbitrary rings \(R,S\), actual two-sided
square-zero ideals \(I,J\), and original coefficient map \(f:R\to S\)
with \(I\subset f^{-1}(J)\). All unit and ideal values retain original noncommutative order.

If original \(m,v\) have equal reductions modulo \(I\), the actual
mapped unit-group maps have equal reductions modulo \(J\), by the native reduction square.

Source: derived here.
-/
theorem mappedUnitGroupLift_reduction (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (m v : G →* Rˣ)
    (heq : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) (x : G) :
    idealUnitReduction J (mappedUnitGroupBase f m x) =
      idealUnitReduction J (mappedUnitGroupBase f v x) := by
  change idealUnitReduction J (Units.map f.toMonoidHom (m x)) =
    idealUnitReduction J (Units.map f.toMonoidHom (v x))
  rw [unitReduction_coefficient_square I J f h (m x),
      unitReduction_coefficient_square I J f h (v x), heq]

/-- **The recovered original lift coefficient is natural in actual ring maps.**
Fix an original group \(G\), arbitrary rings \(R,S\), actual two-sided
square-zero ideals \(I,J\), and original coefficient map \(f:R\to S\)
with \(I\subset f^{-1}(J)\). All unit and ideal values retain original noncommutative order.

For original \(m,v\) with equal reductions, mapping their actual
coefficient \((m(x)v(x)^{-1})-1\) through \(f_I\) equals the native target
coefficient recovered from the mapped original unit-group lifts.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_naturality (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (m v : G →* Rˣ)
    (heq : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) (x : G) :
    idealCoefficientAddMap I J f h (actualUnitLiftIdealCoefficient I hI m v heq x) =
      actualUnitLiftIdealCoefficient J hJ (mappedUnitGroupBase f m) (mappedUnitGroupBase f v)
        (mappedUnitGroupLift_reduction I J f h m v heq) x := by
  apply Subtype.ext
  change f (actualUnitLiftIdealCoefficient I hI m v heq x).val =
    (actualUnitLiftIdealCoefficient J hJ (mappedUnitGroupBase f m) (mappedUnitGroupBase f v)
      (mappedUnitGroupLift_reduction I J f h m v heq) x).val
  rw [actualUnitLiftIdealCoefficient_value, actualUnitLiftIdealCoefficient_value]
  change f ((m x).val * (v x).inv - 1) = f (m x).val * f (v x).inv - 1
  rw [f.map_sub, f.map_mul, f.map_one]

end MathlibExt.UnitGroupLiftReconstruction
