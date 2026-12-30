/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ComplexPointsTopology

/-!
# Tests for the topology of the spaces of complex points

The complex points of a complex variety form a locally compact Hausdorff space, which is compact
when the variety is proper. Closed immersions and open immersions induce closed embeddings and
open embeddings of the spaces of complex points.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ComplexPointsTopology

open CategoryTheory CategoryTheory.Limits Topology
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.ComplexPointsTopology
open MathlibExt.AlgebraicGeometry.PerverseSheaves

example (X : ComplexScheme) [IsComplexVariety X] : T2Space (space X) := t2Space_space X

example (X : ComplexScheme) [IsComplexVariety X] : LocallyCompactSpace (space X) :=
  locallyCompactSpace_space X

/-- The point `Spec ℂ`, as a scheme over itself. -/
abbrev point : ComplexScheme := Over.mk (𝟙 (Spec (.of ℂ)))

instance instSubsingletonSpacePoint : Subsingleton (space point) where
  allEq (p q : ComplexPoints (𝟙 (Spec (.of ℂ)))) := by
    refine ComplexPoints.ext ?_
    rw [← Category.comp_id p.hom, p.hom_comp, ← Category.comp_id q.hom, q.hom_comp]

/-- The structure morphism of a scheme over `ℂ`, as a morphism to the point. -/
abbrev toPoint (X : ComplexScheme) : X ⟶ point := Over.homMk X.hom (Category.comp_id _)

/-- The complex points of a proper scheme form a compact space. -/
example (X : ComplexScheme) [IsProper X.hom] : CompactSpace (space X) :=
  have : IsProper (toPoint X).left := inferInstanceAs (IsProper X.hom)
  ⟨(isProperMap_spaceMap (toPoint X)).isCompact_preimage Set.finite_univ.isCompact⟩

/-- A closed immersion induces a closed embedding on complex points. -/
example {S X : ComplexScheme} (g : S ⟶ X) [IsClosedImmersion g.left] :
    IsClosedEmbedding (spaceMap g) :=
  ⟨isEmbedding_spaceMap g, (isProperMap_spaceMap g).isClosedMap.isClosed_range⟩

/-- An open immersion induces an open embedding on complex points. -/
example {S X : ComplexScheme} (g : S ⟶ X) [IsOpenImmersion g.left] :
    IsOpenEmbedding (spaceMap g) := by
  refine ⟨isEmbedding_spaceMap g, ?_⟩
  have h : {p : ComplexPoints X.hom | p.schemePoint ∈ Set.range g.left} =
      {p | p.Mem g.left.opensRange} :=
    Set.ext fun p ↦ p.schemePoint_mem_iff g.left.opensRange
  rw [range_spaceMap, h]
  exact ComplexPoints.isOpen_setOf_mem g.left.opensRange

end MathlibExtTest.AlgebraicGeometry.ComplexPointsTopology
