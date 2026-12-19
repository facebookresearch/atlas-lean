/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
import MathlibExt.AlgebraicGeometry.SmoothComponents

/-!
# Graphs as finite correspondences

For a morphism of smooth separated finite-type schemes over a field, restrict the graph to each
irreducible component of its source. Smoothness makes these components integral open and closed
subschemes, so projection to the source is finite with image a connected component.
`GraphGeometry.cycle` sums the resulting generators with coefficient one.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

/-- All components of an actual scheme graph give its integral transfer cycle. -/
def finite_correspondence_graph (k : Type) [Field k]
    (U X : SmoothScheme k) (f : U ⟶ X) : GraphGeometry f where
  image z :=
    { support := ⟨closure {graphMap f z.2.1.genericPoint}, isClosed_closure⟩
      represented := by
        have hZ := isClopen_of_mem_irreducibleComponents_of_smooth U.scheme.hom z.2
        have hη := z.2.1.isGenericPoint_genericPoint hZ.isClosed
        let Z : U.scheme.left.Opens := ⟨z.1, hZ.isOpen⟩
        have : IsClosedImmersion Z.ι :=
          IsClosedImmersion.of_isPreimmersion Z.ι (by rw [Z.range_ι]; exact hZ.isClosed)
        have : IrreducibleSpace Z.toScheme := Subtype.irreducibleSpace z.2.1
        have := isDomain_stalk_of_smooth U.scheme.hom
        have : AlgebraicGeometry.IsReduced U.scheme.left := isReduced_of_isReduced_stalk _
        -- The graph is a section of a separated projection, hence a closed immersion.
        let p : productScheme U X ⟶ U.scheme.left := pullback.fst U.scheme.hom X.scheme.hom
        have : IsSeparated p :=
          inferInstanceAs (IsSeparated (pullback.fst U.scheme.hom X.scheme.hom))
        have hfst : graphMap f ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
        have : IsClosedImmersion (graphMap f) := by
          have : IsClosedImmersion (graphMap f ≫ p) := by rw [hfst]; infer_instance
          exact IsClosedImmersion.of_comp _ p
        have hproj : (Z.ι ≫ graphMap f) ≫ p = Z.ι := by
          rw [Category.assoc, hfst, Category.comp_id]
        refine ⟨{
          scheme := Z.toScheme
          integral := isIntegral_of_irreducibleSpace_of_isReduced _
          noetherian := { toCompactSpace := QuasiCompact.compactSpace_of_compactSpace Z.ι }
          inclusion := Z.ι ≫ graphMap f
          finite := ?_
          support_eq := ?_
          component := ?_ }⟩
        · rw [hproj]
          infer_instance
        · change Set.range (graphMap f ∘ Z.ι) = closure {graphMap f z.2.1.genericPoint}
          rw [Set.range_comp, Z.range_ι, ← Set.image_singleton,
            (graphMap f).isClosedEmbedding.closure_image_eq, hη.def]
          rfl
        · refine ⟨z.2.1.genericPoint, ?_⟩
          rw [hproj, Z.range_ι]
          exact (z.2.1.isConnected.subset_connectedComponent hη.mem).antisymm
            (hZ.connectedComponent_subset hη.mem) }
  image_eq _ := rfl

/-- For every morphism $f : U \to X$ of smooth separated finite-type schemes over a field $k$,
assign to each irreducible component $Z$ of $U$ the graph of the restriction of $f$ to $Z$ as an
elementary correspondence. The support formula derived here identifies this graph in
$U \times_k X$ with the closure of the image of the generic point of $Z$ under the graph map.

Source: [C. Mazza, V. Voevodsky and C. A. Weibel, *Lecture notes on motivic cohomology*
(Lecture 1, Definition 1.1 and Example 1.2, p. 3)][mazza2006motivic]. -/
def finite_correspondence_graph_system (k : Type) [Field k] : GraphSystem k where
  geometry := finite_correspondence_graph k
