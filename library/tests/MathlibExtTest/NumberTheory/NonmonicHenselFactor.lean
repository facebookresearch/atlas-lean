/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NonmonicHenselFactor

#print axioms MathlibExt.NumberTheory.hensel_nonmonic_coprime_factor_with_prescribed_degree

open Polynomial IsLocalRing

-- The cubic coefficient reduces to zero; this example checks existence of a monic linear divisor.
example {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] (π : A) (hπ : π ∈ maximalIdeal A) :
    let f : A[X] := C π * X ^ 3 + X ^ 2 - X + C π
    ∃ G H : A[X], f = G * H ∧ G.Monic ∧ G.natDegree = 1 := by
  intro f
  have modπ := (residue_eq_zero_iff π).mpr hπ
  have cop : IsCoprime (X : (ResidueField A)[X]) (X - 1) := ⟨1, -1, by ring⟩
  obtain ⟨G, H, h, _, _, d, m⟩ :=
    MathlibExt.NumberTheory.hensel_nonmonic_coprime_factor_with_prescribed_degree f X (X - 1)
      X_ne_zero cop (by simp [f, modπ]; ring)
  exact ⟨G, H, h, m monic_X, d.trans natDegree_X⟩
