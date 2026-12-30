/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Nullstellensatz.InfinitelyManyVariables
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the strong Nullstellensatz in infinitely many variables

The theorem applies to polynomials over the complex numbers in countably many variables.
-/

open Cardinal MvPolynomial

/-- Over the complex numbers, with variables indexed by the natural numbers, the polynomials
vanishing at every common zero of a set `F` of polynomials form the radical of the ideal that `F`
generates. -/
example (F : Set (MvPolynomial ℕ ℂ)) :
    vanishingIdeal ℂ {y : ℕ → ℂ | ∀ f ∈ F, aeval y f = 0} = (Ideal.span F).radical :=
  vanishingIdeal_setOf_aeval_eq_zero_eq_radical_span_of_lift_mk_lt
    (by simpa [mk_complex] using aleph0_lt_continuum) F
