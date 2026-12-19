/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.KrullDimensionQuotientByElement

/-!
# Tests for the dimension of the quotient by one element

Both parts applied to an element of the maximal ideal of a Noetherian local ring, the first one to
`x = 0`.
-/

namespace MathlibExtTest.RingTheory.KrullDimensionQuotientByElement

open MetaMathlibExt

example (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {(0 : R)}) + 1 :=
  (ringKrullDim_le_quotient_span_singleton_add_one 0 (Ideal.zero_mem _)).1

example (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (x : R)
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim R = ringKrullDim (R ⧸ Ideal.span {x}) + 1 :=
  (ringKrullDim_le_quotient_span_singleton_add_one x hx).2 hmin

end MathlibExtTest.RingTheory.KrullDimensionQuotientByElement
