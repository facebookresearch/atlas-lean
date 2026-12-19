/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitPolynomialBoundary
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitScalarCoefficients

/-!
# Actual coefficient scalar actions on the split polynomial boundary

The original split extension realizes the published alternating polynomial class
as a positive Roos boundary. The actual R1 object chart gives its first-derived
coordinate. Compatible scalar coefficients on all three original towers act on
that coordinate by the corresponding polynomial scalar.

For constant polynomial scalars, vanishing occurs exactly when the original
coefficient is zero. The proof reuses the published annihilator reader and its
actual R1 object chart. The polynomial quotient-to-R1 map is never assumed to be
an isomorphism, and no canonical native R1 connecting transformation is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR

namespace CategoryTheory.Limits.SequentialSplitPolynomial

variable (R : Type uR) [CommRing R]

/-- **Actual compatible coefficient scalars act on the split unit coordinate.**
For \(p\in R[X]\), the first-derived original tower scalar map acts on the
split unit coordinate by \(p\). This is the specialization of the new scalar
coefficient law to the actual original polynomial extension.

Source: derived here. -/
theorem unitRightDerivedCoordinate_scalar (p : Polynomial R) :
    sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (unitLimit R) ≫
          ((SequentialPolynomial.inverseLimit R).rightDerived 1).map
            (sequentialScalarCoefficient p (SequentialPolynomial.tower R)) =
      p • sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (unitLimit R) :=
  sequentialSplitRightDerivedCoordinate_scalar_action p (sequence R) (objectwiseSplitting R)
    (SequentialPolynomial.regular R) (unitLimit R)

/-- **The actual scalar tower map acts on the published derived class.**
For every \(p\in R[X]\), its native first-derived inverse-limit map sends the
split unit value to \(p\) times the same existing alternating derived class.
The action is derived from the actual split coordinate and native object chart.

Source: derived here. -/
theorem unitDerivedClass_scalar (p : Polynomial R) :
    (((SequentialPolynomial.inverseLimit R).rightDerived 1).map
      (sequentialScalarCoefficient p (SequentialPolynomial.tower R))).hom
        (SequentialPolynomial.derivedClass R) = p • SequentialPolynomial.derivedClass R := by
  have h := congrArg (fun f : SequentialPolynomial.regular R ⟶
    SequentialPolynomial.derivedOne R => f.hom (1 : Polynomial R))
      (unitRightDerivedCoordinate_scalar R p)
  change (((SequentialPolynomial.inverseLimit R).rightDerived 1).map
      (sequentialScalarCoefficient p (SequentialPolynomial.tower R))).hom
        ((sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
          (SequentialPolynomial.regular R) (unitLimit R)).hom (1 : Polynomial R)) =
    p • ((sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
      (SequentialPolynomial.regular R) (unitLimit R)).hom (1 : Polynomial R)) at h
  rw [unitRightDerivedCoordinate_one] at h
  exact h

/-- **A constant scalar annihilates the actual derived class exactly when it is zero.**
For \(c\in R\), \(C(c)\) times the published alternating derived class vanishes
if and only if \(c=0\). The actual object chart reads it as the original raw
class, whose constant-annihilator theorem is reused. No quotient isomorphism is assumed.

Source: derived here. -/
theorem constant_smul_unitDerivedClass_zero_iff (c : R) :
    Polynomial.C c • SequentialPolynomial.derivedClass R = 0 ↔ c = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun x : SequentialPolynomial.derivedOne R =>
      (SequentialPolynomial.derivedOneChart R).hom.hom x) h
    rw [map_smul, SequentialPolynomial.derivedClass_readout, map_zero] at hc
    exact (SequentialPolynomial.constant_smul_rawClass_eq_zero_iff R c).mp hc
  · intro h
    have hc := (SequentialPolynomial.constant_smul_rawClass_eq_zero_iff R c).mpr h
    have hd := congrArg (fun x : SequentialPolynomial.limOne R =>
      (SequentialPolynomial.derivedOneChart R).inv.hom x) hc
    rw [map_smul, map_zero] at hd
    exact hd

/-- **Actual constant coefficient tower actions vanish exactly at the zero coefficient.**
For \(c\in R\), the first-derived original scalar tower map of \(C(c)\) kills
the actual split unit value if and only if \(c=0\). This retains the original
module towers and actual native R1 maps over every commutative \(R\).

Source: derived here. -/
theorem unitDerivedClass_constant_coefficient_zero_iff (c : R) :
    (((SequentialPolynomial.inverseLimit R).rightDerived 1).map
      (sequentialScalarCoefficient (Polynomial.C c) (SequentialPolynomial.tower R))).hom
        (SequentialPolynomial.derivedClass R) = 0 ↔ c = 0 := by
  rw [unitDerivedClass_scalar]
  exact constant_smul_unitDerivedClass_zero_iff R c

/-- **An actual nonzero constant coefficient has a nonzero first-derived action.**
For \(c\ne0\), its original scalar tower endomorphism acts nontrivially on the
split unit value. This uses the existing exact constant-annihilator reader,
without a nonzero derived-action premise. The coefficient ring is arbitrary commutative.

Source: derived here. -/
theorem unitDerivedClass_constant_coefficient_ne_zero (c : R) (hc : c ≠ 0) :
    (((SequentialPolynomial.inverseLimit R).rightDerived 1).map
      (sequentialScalarCoefficient (Polynomial.C c) (SequentialPolynomial.tower R))).hom
        (SequentialPolynomial.derivedClass R) ≠ 0 := by
  intro h
  exact hc ((unitDerivedClass_constant_coefficient_zero_iff R c).mp h)

/-- **The original scalar sequence coefficient map retains the split input law.**
For \(p\in R[X]\), its actual compatible scalar map on the constant quotient
system sends the coherent unit to an input whose R1 coordinate is \(p\) times
that of the original unit. This is source naturality for the actual scalar
short-complex map, without compatibility assumptions on chosen splittings.

Source: derived here. -/
theorem unitRightDerivedCoordinate_scalar_input (p : Polynomial R) :
    sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R)
          (unitLimit R ≫ limMap (sequentialScalarCoefficient p (quotientTower R))) =
      p • sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (unitLimit R) :=
  sequentialSplitRightDerivedCoordinate_scalar_input p (sequence R) (objectwiseSplitting R)
    (SequentialPolynomial.regular R) (unitLimit R)

end CategoryTheory.Limits.SequentialSplitPolynomial
