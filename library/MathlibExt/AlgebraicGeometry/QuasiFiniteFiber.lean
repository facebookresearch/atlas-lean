/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_
subset_fiber_of_not_quasiFiniteAt_monoidalV2.lean`
and
`P2M/Sol/S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_
subset_fiber_of_not_quasiFiniteAt_monoidalV2.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Topology.NoetherianSpace

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

/-- A point at which a locally finite type morphism of schemes is not
quasi-finite lies on a nontrivial irreducible closed subset of the source
that maps into the closure of the image point. The subset is only asserted
to lie over `closure {f x}`, not over the set-theoretic fibre of `f x`. -/
public theorem Scheme.Hom.exists_isClosed_isIrreducible_subset_preimage_closure_of_not_quasiFiniteAt
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
    (hx : ¬ f.QuasiFiniteAt x) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ x ∈ Z ∧ Z ≠ {x} ∧
      Z ⊆ f.base ⁻¹' closure {f.base x} := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber] at hx
  set y := f.base x with hy
  set F := f.fiber y with hF
  set x₀ : F := f.asFiber x with hx₀
  haveI : IsLocallyNoetherian F :=
    inferInstanceAs (IsLocallyNoetherian (Limits.pullback f (Y.fromSpecResidueField y)))
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := F) (x := x₀)
    (U := ⊤) trivial
  haveI : IsAffine U := hU
  haveI : IsNoetherian (U : Scheme.{u}) := { }
  set u₀ : (U : Scheme.{u}) := ⟨x₀, hxU⟩ with hu₀
  obtain ⟨o, ho, hone, hoW⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      _ (irreducibleComponent_mem_irreducibleComponents u₀)
  set g : (U : Scheme.{u}) ⟶ X := U.ι ≫ f.fiberι y with hg
  have hginj : Function.Injective g.base := by
    intro a b hab
    have h1 : (f.fiberι y).base (U.ι.base a) = (f.fiberι y).base (U.ι.base b) := hab
    rw [← Scheme.Hom.fiberHomeo_apply, ← Scheme.Hom.fiberHomeo_apply] at h1
    have h2 := (f.fiberHomeo y).injective (Subtype.ext h1)
    exact U.ι.injective h2
  have hgx : g.base u₀ = x := by
    change (f.fiberι y).base (U.ι.base u₀) = x
    have hι : U.ι.base u₀ = x₀ := rfl
    rw [hι]
    exact Scheme.Hom.fiberι_asFiber f x
  have hgf : ∀ a, f.base (g.base a) = y := by
    intro a
    have hmem : g.base a ∈ Set.range (f.fiberι y).base := ⟨U.ι.base a, rfl⟩
    rw [Scheme.Hom.range_fiberι] at hmem
    exact hmem
  refine ⟨closure (g.base '' irreducibleComponent u₀), isClosed_closure,
    (isIrreducible_irreducibleComponent.image g.base g.continuous.continuousOn).closure,
    subset_closure ⟨u₀, mem_irreducibleComponent, hgx⟩, ?_, ?_⟩
  · intro hZ
    have hou : o = {u₀} := hone.subset_singleton_iff.mp fun w hw => by
      have hmem : g.base w ∈ closure (g.base '' irreducibleComponent u₀) :=
        subset_closure ⟨w, hoW hw, rfl⟩
      rw [hZ, Set.mem_singleton_iff, ← hgx] at hmem
      exact hginj hmem
    have himg := U.ι.isOpenEmbedding.isOpenMap o ho
    rw [hou, Set.image_singleton] at himg
    exact hx himg
  · refine closure_minimal ?_ (isClosed_closure.preimage f.continuous)
    rintro _ ⟨a, -, rfl⟩
    change f.base (g.base a) ∈ closure {f.base x}
    rw [hgf]
    exact subset_closure rfl

end AlgebraicGeometry
