/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Smooth.LocalizationQuotientBaseChange

/-! Tests for `MathlibExt.RingTheory.Smooth.LocalizationQuotientBaseChange`. -/

namespace LocalizationQuotientBaseChangeTest

open MvPolynomial

#check @MvPolynomial.formallySmooth_localization_away_map

/-- Base change of a localized plane curve to a field. -/
example {A L : Type} [CommRing A] [Field L] [Algebra A L] (f g : MvPolynomial (Fin 2) A)
    [Algebra.FormallySmooth A (Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) g))] :
    Algebra.FormallySmooth L (Localization.Away (Ideal.Quotient.mk
      (Ideal.span {map (algebraMap A L) f}) (map (algebraMap A L) g))) :=
  formallySmooth_localization_away_map f g

end LocalizationQuotientBaseChangeTest
