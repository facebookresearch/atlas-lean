/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.TateShapiro

/-!
# Boundary maps in Shapiro's lemma for Tate cohomology

The examples test the connecting maps in degrees $-1$ and $0$.
-/

open CategoryTheory MathlibExt.RepresentationTheory.TateShapiroWanted

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (H : Subgroup G)
    (S : ShortComplex (Rep.{u} k H)) (hS : S.ShortExact)

-- Coinduction both preserves and reflects the vanishing of the boundary across the norm.
open Classical in
example : TateCohomology.δ (hS.map_of_exact (Rep.coindFunctor k H.subtype)) (-1) = 0 ↔
    TateCohomology.δ hS (-1) = 0 := by
  obtain ⟨sh, comm, _⟩ := shapiro k G H
  have h := comm S hS (-1)
  constructor
  · intro hG
    apply (cancel_epi ((sh (-1)).app S.X₃).hom).1
    rw [← h, hG, Limits.zero_comp, Limits.comp_zero]
  · intro hH
    apply (cancel_mono ((sh (-1 + 1)).app S.X₁).hom).1
    rw [h, hH, Limits.comp_zero, Limits.zero_comp]

-- The degree-zero comparison carries the next boundary to ordinary Shapiro in degree one.
open Classical in
example : ∃ e : tateCohomology (Rep.coind H.subtype S.X₃) 0 ≅ tateCohomology S.X₃ 0,
    TateCohomology.δ (hS.map_of_exact (Rep.coindFunctor k H.subtype)) 0 ≫
        ((TateCohomology.isoGroupCohomology 1).app (Rep.coind H.subtype S.X₁)).hom ≫
        (groupCohomology.coindIso S.X₁ 1).hom =
      e.hom ≫ TateCohomology.δ hS 0 ≫ ((TateCohomology.isoGroupCohomology 1).app S.X₁).hom := by
  obtain ⟨sh, comm, pos⟩ := shapiro k G H
  refine ⟨(sh 0).app S.X₃, ?_⟩
  rw [← pos S.X₁ 1, ← Category.assoc]
  erw [comm S hS 0, Category.assoc]
