/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DimensionZeroFinite
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Tests for schemes of finite type over a field of dimension zero

* The spectrum of a field `k`, over itself, has dimension zero, so the theorem applies to it: it
  is a disjoint union of spectra of local Artinian `k`-algebras of finite dimension.
* A scheme of dimension zero and of finite type over a field has finitely many points.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MathlibExtTest.AlgebraicGeometry.DimensionZeroFinite

-- The spectrum of a field has dimension zero.
theorem topologicalKrullDim_spec_field (k : Type u) [Field k] :
    topologicalKrullDim (Spec (CommRingCat.of k)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum k) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

-- So the theorem applies to `Spec k` over itself.
example (k : Type u) [Field k] :
    ∃ (ι : Type u) (A : ι → CommRingCat.{u}) (φ : ∀ i, CommRingCat.of k ⟶ A i)
      (e : (∐ fun i => Spec (A i)) ≅ Spec (CommRingCat.of k)),
      (∀ i, IsLocalRing (A i) ∧ IsArtinianRing (A i) ∧ (φ i).hom.Finite) ∧
      ∀ i, Sigma.ι (fun i => Spec (A i)) i ≫ e.hom ≫ 𝟙 _ = Spec.map (φ i) :=
  (exists_iso_sigma_spec_and_isFinite_of_topologicalKrullDim_eq_zero (𝟙 _)
    (topologicalKrullDim_spec_field k)).1

-- A scheme of dimension zero and of finite type over a field has finitely many points.
example {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hX : topologicalKrullDim X = 0) : Finite X := by
  have : IsFinite f :=
    ((exists_iso_sigma_spec_and_isFinite_of_topologicalKrullDim_eq_zero f hX).2 ‹_›).2
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let y : Spec (CommRingCat.of k) := (default : PrimeSpectrum k)
  have hy : f ⁻¹' {y} = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
  have h := f.finite_preimage_singleton y
  rw [hy] at h
  exact Set.finite_univ_iff.mp h

end MathlibExtTest.AlgebraicGeometry.DimensionZeroFinite
