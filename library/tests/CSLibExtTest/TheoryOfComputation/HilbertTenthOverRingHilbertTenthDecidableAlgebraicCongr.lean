/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableAlgebraicCongr

/-!
# Tests for Hilbert's tenth problem over a ring of algebraic numbers does not depend on the presentation

Forward and backward uses of the congruence on the whole ring, transitivity across three
presentations on the prime subring, and a use on the ring of algebraic integers.
-/

open Cslib.HilbertTenthOverRingWanted Cslib.Decidability.HilbertTenth

namespace CSLibExtTest.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableAlgebraicCongr

example {P₁ P₂ : ComputablePresentation (AlgebraicClosure ℚ)}
    (h₁₂ : P₁.toCoding.ConvertsTo P₂.toCoding)
    (h₂₁ : P₂.toCoding.ConvertsTo P₁.toCoding)
    (hDec : HilbertTenthDecidableAlgebraic P₁ (⊤ : Subring (AlgebraicClosure ℚ))) :
    HilbertTenthDecidableAlgebraic P₂ (⊤ : Subring (AlgebraicClosure ℚ)) :=
  (hilbertTenthDecidableAlgebraic_congr h₁₂ h₂₁ _).mp hDec

example {P₁ P₂ : ComputablePresentation (AlgebraicClosure ℚ)}
    (h₁₂ : P₁.toCoding.ConvertsTo P₂.toCoding)
    (h₂₁ : P₂.toCoding.ConvertsTo P₁.toCoding)
    (hDec : HilbertTenthDecidableAlgebraic P₂ (⊤ : Subring (AlgebraicClosure ℚ))) :
    HilbertTenthDecidableAlgebraic P₁ (⊤ : Subring (AlgebraicClosure ℚ)) :=
  (hilbertTenthDecidableAlgebraic_congr h₁₂ h₂₁ _).mpr hDec

example {P₁ P₂ P₃ : ComputablePresentation (AlgebraicClosure ℚ)}
    (h₁₂ : P₁.toCoding.ConvertsTo P₂.toCoding)
    (h₂₁ : P₂.toCoding.ConvertsTo P₁.toCoding)
    (h₂₃ : P₂.toCoding.ConvertsTo P₃.toCoding)
    (h₃₂ : P₃.toCoding.ConvertsTo P₂.toCoding) :
    HilbertTenthDecidableAlgebraic P₁ (⊥ : Subring (AlgebraicClosure ℚ)) ↔
      HilbertTenthDecidableAlgebraic P₃ (⊥ : Subring (AlgebraicClosure ℚ)) :=
  (hilbertTenthDecidableAlgebraic_congr h₁₂ h₂₁ _).trans
    (hilbertTenthDecidableAlgebraic_congr h₂₃ h₃₂ _)

example {P₁ P₂ : ComputablePresentation (AlgebraicClosure ℚ)}
    (h₁₂ : P₁.toCoding.ConvertsTo P₂.toCoding)
    (h₂₁ : P₂.toCoding.ConvertsTo P₁.toCoding) :
    HilbertTenthDecidableAlgebraic P₁ (integralClosure ℤ (AlgebraicClosure ℚ)).toSubring ↔
      HilbertTenthDecidableAlgebraic P₂ (integralClosure ℤ (AlgebraicClosure ℚ)).toSubring :=
  hilbertTenthDecidableAlgebraic_congr h₁₂ h₂₁ _

end CSLibExtTest.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableAlgebraicCongr
