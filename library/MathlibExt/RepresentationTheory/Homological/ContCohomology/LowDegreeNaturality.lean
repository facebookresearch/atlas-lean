/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Naturality of degree-zero continuous cohomology

The canonical comparison between degree-zero continuous cohomology and
invariants is natural simultaneously in a contravariant continuous group map
and a covariant coefficient morphism.  We first expose the exact projection
formula used to prove that square.

## Main declarations

* `ContinuousCohomology.π_comp_zeroIso_hom`
* `ContinuousCohomology.zeroIso_naturality`
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace ContinuousCohomology

open TopRep ContRepresentation

universe u v w

variable {k : Type u} {G : Type v}
variable [Ring k] [TopologicalSpace k]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Projection to degree-zero cohomology followed by `zeroIso` is the
literal cycle-kernel comparison followed by evaluation at one. -/
theorem π_comp_zeroIso_hom
    (X : TopRep.{max v w, u, v} k G) :
    π X 0 ≫ (zeroIso X).hom =
      (cocycles₀Iso X).hom ≫ (TopModuleCat.ofIso (d₀kerIso X)).hom := by
  unfold zeroIso
  simp

/-- The degree-zero continuous cohomology/invariants comparison is natural
simultaneously in the contravariant group map and coefficient morphism. -/
theorem zeroIso_naturality
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep.{max v w, u, v} k G}
    {Y : TopRep.{max v w, u, v} k H}
    (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    map φ f 0 ≫ (zeroIso Y).hom =
      (zeroIso X).hom ≫ TopRep.invariantsResMap (φ : H →* G) f := by
  apply (cancel_epi (π X 0)).1
  rw [π_map_assoc]
  calc
    (cocyclesMap φ f 0 ≫ π Y 0) ≫ (zeroIso Y).hom =
        cocyclesMap φ f 0 ≫ (cocycles₀Iso Y).hom ≫
          (TopModuleCat.ofIso (d₀kerIso Y)).hom := by
            rw [Category.assoc, π_comp_zeroIso_hom]
    _ = (cocycles₀Iso X).hom ≫
        (TopModuleCat.ofIso (d₀kerIso X)).hom ≫
        TopRep.invariantsResMap (φ : H →* G) f := by
          ext c
          exact (congrArg (fun z ↦ z.1 1) (ConcreteCategory.congr_hom
            (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 0) c)).trans
              (congrArg (fun g ↦ f.hom ((((homogeneousCochains X).iCycles 0).hom c).1 g))
                (map_one φ))
    _ = π X 0 ≫ (zeroIso X).hom ≫
        TopRep.invariantsResMap (φ : H →* G) f := by
          have h := congrArg
            (fun q ↦ q ≫ TopRep.invariantsResMap (φ : H →* G) f)
            (π_comp_zeroIso_hom X)
          simpa only [Category.assoc] using h.symm

end ContinuousCohomology
