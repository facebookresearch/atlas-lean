/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ReducedQuotientOfNormal

/-! Tests for `MathlibExt.RingTheory.ReducedQuotientOfNormal`. -/

namespace ReducedQuotientOfNormalTest

#check @isReduced_quotient_span_singleton_of_isIntegrallyClosed

/-- For an integrally closed noetherian domain, the normality hypothesis holds at every prime. -/
example (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] {ϖ : A} (hϖ : ϖ ≠ 0)
    (hnormal : ∀ (P : Ideal A) [P.IsPrime], IsIntegrallyClosed (Localization.AtPrime P))
    (hunif : ∀ (P : Ideal A) [P.IsPrime], P ∈ (Ideal.span {ϖ}).minimalPrimes →
      IsLocalRing.maximalIdeal (Localization.AtPrime P) =
        Ideal.span {(algebraMap A (Localization.AtPrime P) ϖ)}) :
    IsReduced (A ⧸ Ideal.span {ϖ}) :=
  isReduced_quotient_span_singleton_of_isIntegrallyClosed hϖ (fun P _ _ => hnormal P) hunif

end ReducedQuotientOfNormalTest
