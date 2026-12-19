/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.NoetherNormalizationDimension

/-!
# Tests for the dimension given by a Noether normalization

The identity of `K[z₀, z₁]` is a finite injective map, so the polynomial ring has dimension `2`, and
every nonzero finitely generated algebra has natural-number dimension.
-/

namespace MathlibExtTest.RingTheory.NoetherNormalizationDimension

open MetaMathlibExt

example (K : Type*) [Field K] : ringKrullDim (MvPolynomial (Fin 2) K) = 2 :=
  (ringKrullDim_eq_of_noetherNormalization (R := MvPolynomial (Fin 2) K) (AlgHom.id K _)
    Function.injective_id (RingHom.Finite.id _)).2.1

example (K R : Type*) [Field K] [CommRing R] [Nontrivial R] [Algebra K R]
    [Algebra.FiniteType K R] : ∃ m : ℕ, ringKrullDim R = m := by
  obtain ⟨s, g, hg, hgf⟩ := exists_finite_inj_algHom_of_fg K R
  exact (ringKrullDim_eq_of_noetherNormalization g hg hgf).2.2

end MathlibExtTest.RingTheory.NoetherNormalizationDimension
