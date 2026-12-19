/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialCoherentLift
public import Mathlib.Data.ZMod.Basic

/-!
# Integral and zero-divisor controls for actual polynomial lifts

The same original off-diagonal polynomial tower has a nonzero period-two
middle lift for \(1-X^2\), over both \(\mathbb Z\) and \(\mathbb Z/6\).
The original unit input has no coherent middle lift. The full polynomial
lifting criterion is the principal ideal \((1-X^2)\) in both rings.

These are actual limit maps and original positive/right-derived coordinates,
with the zero-divisor coefficient ring retained throughout.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.SequentialSplitPolynomial

namespace MathlibExtTest.SequentialPolynomialCoherentLifts

/-- **Integral nonzero lift.** In the original \(\mathbb Z[X]\)-module
sequence, \(x_{1-X^2}\) and its actual periodic coherent lift are both nonzero.
The quotient readout is the original \(\lim(g)\).

Source: derived here. -/
theorem integral_nonzero_periodic_lift :
    polynomialQuotientInput ℤ (SequentialPolynomial.annihilatorPolynomial ℤ) ≠ 0 ∧
      (periodicCoherentLift ℤ).val ≠ 0 ∧
      (periodicCoherentLift ℤ).val ≫ limMap (sequence ℤ).g =
        polynomialQuotientInput ℤ (SequentialPolynomial.annihilatorPolynomial ℤ) :=
  ⟨annihilatorInput_ne_zero ℤ, periodicCoherentLift_ne_zero ℤ,
    periodicCoherentLift_quotient ℤ⟩

/-- **Zero-divisor nonzero lift.** For the same polynomial sequence over
\(\mathbb Z/6\), the principal-generator input and periodic coherent lift
remain nonzero. No domain hypothesis is added to the coefficient ring.

Source: derived here. -/
theorem mod_six_nonzero_periodic_lift :
    polynomialQuotientInput (ZMod 6) (SequentialPolynomial.annihilatorPolynomial (ZMod 6)) ≠ 0 ∧
      (periodicCoherentLift (ZMod 6)).val ≠ 0 ∧
      (periodicCoherentLift (ZMod 6)).val ≫ limMap (sequence (ZMod 6)).g =
        polynomialQuotientInput (ZMod 6) (SequentialPolynomial.annihilatorPolynomial (ZMod 6)) :=
  ⟨annihilatorInput_ne_zero (ZMod 6), periodicCoherentLift_ne_zero (ZMod 6),
    periodicCoherentLift_quotient (ZMod 6)⟩

/-- **The first two integral middle components.** The actual periodic
lift evaluated on one has successive coordinates
\((-1,1-X^2)\) and \((-X,1-X^2)\) in the original \(\mathbb Z[X]\)-module tower.

Source: derived here. -/
theorem integral_first_two_components :
    ((periodicCoherentLift ℤ).val ≫ limit.π (middleTower ℤ) (op 0)).hom 1 =
        (-1, SequentialPolynomial.annihilatorPolynomial ℤ) ∧
      ((periodicCoherentLift ℤ).val ≫ limit.π (middleTower ℤ) (op 1)).hom 1 =
        (-Polynomial.X, SequentialPolynomial.annihilatorPolynomial ℤ) := by
  constructor <;> rw [periodicCoherentLift_apply] <;>
    simp [SequentialPolynomial.periodic, SequentialPolynomial.symbol]

/-- **The first two zero-divisor middle components.** The same original
\((\mathbb Z/6)[X]\)-module tower has identical signed periodic components;
the coefficient ring and the actual middle-limit map are unchanged.

Source: derived here. -/
theorem mod_six_first_two_components :
    ((periodicCoherentLift (ZMod 6)).val ≫
      limit.π (middleTower (ZMod 6)) (op 0)).hom 1 =
        (-1, SequentialPolynomial.annihilatorPolynomial (ZMod 6)) ∧
      ((periodicCoherentLift (ZMod 6)).val ≫
        limit.π (middleTower (ZMod 6)) (op 1)).hom 1 =
          (-Polynomial.X, SequentialPolynomial.annihilatorPolynomial (ZMod 6)) := by
  constructor <;> rw [periodicCoherentLift_apply] <;>
    simp [SequentialPolynomial.periodic, SequentialPolynomial.symbol]

/-- **The integral unit still has no coherent lift.** In the same
\(\mathbb Z[X]\)-module sequence, the original unit-limit map does not factor
through the actual middle limit. The periodic lifted input does not change it.

Source: derived here. -/
theorem integral_unit_no_lift :
    ¬ ∃ y : SequentialPolynomial.regular ℤ ⟶ limit (middleTower ℤ),
      y ≫ limMap (sequence ℤ).g = unitLimit ℤ :=
  unitLimit_no_middle_lift ℤ

/-- **The zero-divisor unit still has no coherent lift.** In the original
sequence over \(\mathbb Z/6\), the same unit input has no coherent middle-limit
lift, retaining the nontrivial coefficient ring with zero divisors.

Source: derived here. -/
theorem mod_six_unit_no_lift :
    ¬ ∃ y : SequentialPolynomial.regular (ZMod 6) ⟶ limit (middleTower (ZMod 6)),
      y ≫ limMap (sequence (ZMod 6)).g = unitLimit (ZMod 6) :=
  unitLimit_no_middle_lift (ZMod 6)

/-- **Integral polynomial lifting criterion.** For every \(p\in\mathbb Z[X]\),
its actual quotient-limit input lifts exactly when
\(p\in(1-X^2)\); the quantifier retains all polynomials.

Source: derived here. -/
theorem integral_polynomial_criterion (p : Polynomial ℤ) :
    (∃ y : SequentialPolynomial.regular ℤ ⟶ limit (middleTower ℤ),
      y ≫ limMap (sequence ℤ).g = polynomialQuotientInput ℤ p) ↔
      p ∈ SequentialPolynomial.annihilatorIdeal ℤ :=
  polynomialQuotientInput_has_lift_iff ℤ p

/-- **Zero-divisor polynomial lifting criterion.** For every
\(p\in(\mathbb Z/6)[X]\), the identical principal-ideal criterion detects
actual coherent lifting in the original module sequence.

Source: derived here. -/
theorem mod_six_polynomial_criterion (p : Polynomial (ZMod 6)) :
    (∃ y : SequentialPolynomial.regular (ZMod 6) ⟶ limit (middleTower (ZMod 6)),
      y ≫ limMap (sequence (ZMod 6)).g = polynomialQuotientInput (ZMod 6) p) ↔
      p ∈ SequentialPolynomial.annihilatorIdeal (ZMod 6) :=
  polynomialQuotientInput_has_lift_iff (ZMod 6) p

/-- **Actual first-derived criterion over the zero-divisor ring.** The
native transported \(R^1\lim\)-coordinate of every polynomial input over
\(\mathbb Z/6\) vanishes exactly on the same principal ideal.

Source: derived here. -/
theorem mod_six_actual_first_derived_criterion (p : Polynomial (ZMod 6)) :
    sequentialSplitRightDerivedCoordinate (sequence (ZMod 6))
        (objectwiseSplitting (ZMod 6)) (SequentialPolynomial.regular (ZMod 6))
        (polynomialQuotientInput (ZMod 6) p) = 0 ↔
      p ∈ SequentialPolynomial.annihilatorIdeal (ZMod 6) :=
  polynomialQuotientInput_rightDerived_zero_iff (ZMod 6) p

end MathlibExtTest.SequentialPolynomialCoherentLifts
