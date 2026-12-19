/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitPolynomialCoefficients
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatSixMappedHomologyDefect
public import Mathlib.Data.ZMod.Basic

/-!
# Integral and zero-divisor R1 coordinates of original split inverse systems

The original alternating polynomial extension is objectwise split over every
nontrivial commutative coefficient ring. Its coherent quotient unit has a nonzero
actual first-derived coordinate, so it has no coherent middle lift.

Over the integers, every nonzero constant coefficient has a nonzero first-derived
action on the unit class. Over \(\mathbb Z/6\), constants two and three still act
nontrivially, while both composite actions are zero. These are the original
compatible scalar tower maps and the actual native R1 inverse-limit functor maps.
The same mod-six coefficient ring is genuinely nonflat over the integers.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.SequentialSplitPolynomial

namespace MathlibExtTest.SequentialSplitPolynomialR1

/-- **The integral original split extension has a nonzero R1 unit coordinate.**
For coefficient ring \(\mathbb Z\), its actual native short exact sequence is
objectwise split, the constructed first-derived coordinate is nonzero, and the
original coherent quotient unit has no coherent middle lift. The polynomial
witness is reused from the published owner, with all native contexts retained.

Source: derived here. -/
theorem integral_split_nonzero_profile :
    (sequence ℤ).ShortExact ∧
      sequentialSplitRightDerivedCoordinate (sequence ℤ) (objectwiseSplitting ℤ)
        (SequentialPolynomial.regular ℤ) (unitLimit ℤ) ≠ 0 ∧
      ¬ ∃ b : SequentialPolynomial.regular ℤ ⟶ limit (middleTower ℤ),
        b ≫ limMap (sequence ℤ).g = unitLimit ℤ :=
  ⟨sequence_shortExact ℤ, unitRightDerivedCoordinate_ne_zero ℤ, unitLimit_no_middle_lift ℤ⟩

/-- **Every nonzero integral constant has a nonzero actual R1 coefficient action.**
For \(c\ne0\) in \(\mathbb Z\), the original scalar tower endomorphism \(C(c)\)
acts nontrivially on the actual unit-derived class of the integral split extension.
No derived-action nonzero premise is assumed.

Source: derived here. -/
theorem integral_constant_action_ne_zero (c : ℤ) (hc : c ≠ 0) :
    (((SequentialPolynomial.inverseLimit ℤ).rightDerived 1).map
      (sequentialScalarCoefficient (Polynomial.C c) (SequentialPolynomial.tower ℤ))).hom
        (SequentialPolynomial.derivedClass ℤ) ≠ 0 :=
  unitDerivedClass_constant_coefficient_ne_zero ℤ c hc

/-- **The mod-six split extension has two nonzero original coefficient actions.**
The natural scalar tower maps of constants two and three act nontrivially on
its actual native first-derived unit class. The same original objectwise split
extension and native polynomial witness are retained.

Source: derived here. -/
theorem modSix_two_three_actions_ne_zero :
    (((SequentialPolynomial.inverseLimit (ZMod 6)).rightDerived 1).map
      (sequentialScalarCoefficient (Polynomial.C (2 : ZMod 6))
        (SequentialPolynomial.tower (ZMod 6)))).hom
          (SequentialPolynomial.derivedClass (ZMod 6)) ≠ 0 ∧
      (((SequentialPolynomial.inverseLimit (ZMod 6)).rightDerived 1).map
        (sequentialScalarCoefficient (Polynomial.C (3 : ZMod 6))
          (SequentialPolynomial.tower (ZMod 6)))).hom
            (SequentialPolynomial.derivedClass (ZMod 6)) ≠ 0 := by
  constructor
  · exact unitDerivedClass_constant_coefficient_ne_zero (ZMod 6) 2 (by decide)
  · exact unitDerivedClass_constant_coefficient_ne_zero (ZMod 6) 3 (by decide)

/-- **Both composites of the two nonzero mod-six R1 actions vanish.** The
actual native first-derived actions of constant three then two, and two then
three, both send the original unit class to zero. This uses linearity of the
actual module morphisms and \(2\cdot3=3\cdot2=0\) in \(\mathbb Z/6\).

Source: derived here. -/
theorem modSix_two_three_composites_zero :
    (((SequentialPolynomial.inverseLimit (ZMod 6)).rightDerived 1).map
      (sequentialScalarCoefficient (Polynomial.C (2 : ZMod 6))
        (SequentialPolynomial.tower (ZMod 6)))).hom
          ((((SequentialPolynomial.inverseLimit (ZMod 6)).rightDerived 1).map
            (sequentialScalarCoefficient (Polynomial.C (3 : ZMod 6))
              (SequentialPolynomial.tower (ZMod 6)))).hom
                (SequentialPolynomial.derivedClass (ZMod 6))) = 0 ∧
      (((SequentialPolynomial.inverseLimit (ZMod 6)).rightDerived 1).map
        (sequentialScalarCoefficient (Polynomial.C (3 : ZMod 6))
          (SequentialPolynomial.tower (ZMod 6)))).hom
            ((((SequentialPolynomial.inverseLimit (ZMod 6)).rightDerived 1).map
              (sequentialScalarCoefficient (Polynomial.C (2 : ZMod 6))
                (SequentialPolynomial.tower (ZMod 6)))).hom
                  (SequentialPolynomial.derivedClass (ZMod 6))) = 0 := by
  have h32 : Polynomial.C (3 : ZMod 6) * Polynomial.C (2 : ZMod 6) =
      (0 : Polynomial (ZMod 6)) := by
    rw [← Polynomial.C_mul, show (3 : ZMod 6) * 2 = 0 by decide, Polynomial.C_0]
  have h23 : Polynomial.C (2 : ZMod 6) * Polynomial.C (3 : ZMod 6) =
      (0 : Polynomial (ZMod 6)) := by
    rw [← Polynomial.C_mul, show (2 : ZMod 6) * 3 = 0 by decide, Polynomial.C_0]
  constructor
  · rw [unitDerivedClass_scalar, map_smul, unitDerivedClass_scalar, smul_smul, h32, zero_smul]
  · rw [unitDerivedClass_scalar, map_smul, unitDerivedClass_scalar, smul_smul, h23, zero_smul]

/-- **The genuine nonflat mod-six ring retains the original split R1 obstruction.**
The same \(\mathbb Z/6\) coefficient ring is nonflat over \(\mathbb Z\). Its
original split inverse-system sequence is short exact and has a nonzero actual
first-derived unit coordinate. Both scalar actions are nonzero, with zero
composites as established above. No flatness or coherent-lift outcome is assumed.

Source: derived here. -/
theorem modSix_nonflat_split_profile :
    ¬ Module.Flat ℤ (ZMod 6) ∧ (sequence (ZMod 6)).ShortExact ∧
      sequentialSplitRightDerivedCoordinate (sequence (ZMod 6))
        (objectwiseSplitting (ZMod 6)) (SequentialPolynomial.regular (ZMod 6))
          (unitLimit (ZMod 6)) ≠ 0 :=
  ⟨MathlibExtTest.NonflatSixMappedHomologyDefect.coefficient_not_flat,
    sequence_shortExact (ZMod 6), unitRightDerivedCoordinate_ne_zero (ZMod 6)⟩

end MathlibExtTest.SequentialSplitPolynomialR1
