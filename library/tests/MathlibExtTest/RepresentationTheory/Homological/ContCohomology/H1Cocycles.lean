/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1Cocycles

open ContinuousCohomology

#check @ContinuousCohomology.oneCocycles
#check @ContinuousCohomology.oneCoboundaries
#check @ContinuousCohomology.oneCocyclesEquiv
#check @ContinuousCohomology.oneCocyclesMap_mem_oneCoboundaries_iff

-- The inhomogeneous form of a homogeneous `1`-cocycle is its restriction to `1`.
example {k G : Type} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep k G)
    (h : Continuous fun p : G × X ↦ X.ρ p.1 p.2)
    (σ : ((TopRep.homogeneousCochains X).d 1 2).hom.ker) (g : G) :
    ((oneCocyclesEquiv h σ : oneCocycles X) : C(G, X)) g = σ.1.1 1 g := rfl

-- Coboundaries are cocycles.
example {k G : Type} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep k G) (f : C(G, X)) (hf : f ∈ oneCoboundaries X) :
    f ∈ oneCocycles X :=
  oneCoboundaries_le_oneCocycles X hf
