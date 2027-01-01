/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Support

/-- Let `M` be a finitely generated module over a commutative ring `R` with identity.
The radical of its annihilator is the ideal of scalars `a` for which a single positive power
of `a` kills every element of `M`. This ideal is the intersection of the prime ideals at which
`M` has nonzero localization. An empty intersection denotes the whole ring `R`.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra*
(1 September 2013, Definition (13.28) and Proposition (13.29) with proof,
p. 80) (not read; unverified)][altmanKleiman2013term]. -/
public theorem Module.radical_annihilator_eq_iInf_support (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (Module.annihilator R M).radical = ⨅ p ∈ Module.support R M, p.asIdeal := by
  rw [Module.support_eq_zeroLocus]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _).symm
