/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Spectrum.Maximal.SemilocalDecomposition

-- The empty product: the canonical map is bijective even for the zero ring.
example (R : Type*) [CommRing R] [Subsingleton R] :
    Function.Bijective (MaximalSpectrum.toPiLocalization R) := by
  obtain ⟨⟨e, he⟩, _⟩ := MaximalSpectrum.exists_ringEquiv_piLocalization_and_isMaximal
    (R := R) (Set.toFinite _) (fun x _ ↦ ⟨1, Subsingleton.elim _ _⟩)
  have h : ⇑(MaximalSpectrum.toPiLocalization R) = ⇑e :=
    funext fun x ↦ (funext (he x)).symm
  rw [h]
  exact e.bijective
