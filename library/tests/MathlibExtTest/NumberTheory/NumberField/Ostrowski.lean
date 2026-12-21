/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.Ostrowski

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

-- The infinite-place constructor recovers the ordinary complex modulus, without squaring.
example (σ : K →+* ℂ) (x : K) :
    (Place.infinitePlace (InfinitePlace.mk σ)).absoluteValue x = ‖σ x‖ := rfl

-- The finite-place constructor uses the ideal norm, not an arbitrary equivalent normalization.
example (P : HeightOneSpectrum (𝓞 K)) (x : K) :
    (Place.finitePlace (FinitePlace.mk P)).absoluteValue x = HeightOneSpectrum.adicAbv K P x :=
  FinitePlace.norm_embedding P x

#print axioms NumberField.Place.absoluteValue
#print axioms NumberField.existsUnique_place_isEquiv
