/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModelContracts

/-! # DG trivial fibration test: onto objects, degreewise surjective quasi-isomorphisms on Homs -/

public section

open CategoryTheory MathlibExt.DGSource

namespace MathlibExt.CategoryTheory.DGModelContracts

universe u

/-- A DG functor surjective on objects and a surjective quasi-isomorphism on each Hom
complex is a trivial fibration. The isomorphisms required by the isofibration condition
lift by full faithfulness on homotopy categories. -/
theorem isTrivialFibration_of_surjective {k : Type u} [CommRing k] {C D : DGCat k}
    (p : C ⟶ D) (hobj : Function.Surjective p.obj) (hq : p.IsQuasiFullyFaithful)
    (hs : ∀ (x y : C) (n : ℤ), Function.Surjective ((p.map x y).f n)) :
    IsTrivialFibration p := by
  refine ⟨⟨hs, ?_⟩, (EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj p).2
    ⟨hq, ⟨fun y ↦ ?_⟩⟩⟩
  · let H := p.mapDGHomotopyCategory
    let fullH : H.Full := hq.full_mapDGHomotopyCategory
    let faithfulH : H.Faithful := hq.faithful_mapDGHomotopyCategory
    intro x y e
    obtain ⟨y', hy'⟩ := hobj (DGHomotopyCategory.underlying k y)
    have hy : H.obj (DGHomotopyCategory.of k y') = y := DGHomotopyCategory.ext k hy'
    refine ⟨_, H.preimageIso (e ≪≫ eqToIso hy.symm), hy, ?_⟩
    apply Iso.ext
    simp [H]
  · obtain ⟨x, hx⟩ := hobj (DGHomotopyCategory.underlying k y)
    exact ⟨DGHomotopyCategory.of k x, ⟨eqToIso (DGHomotopyCategory.ext k hx)⟩⟩

end MathlibExt.CategoryTheory.DGModelContracts
