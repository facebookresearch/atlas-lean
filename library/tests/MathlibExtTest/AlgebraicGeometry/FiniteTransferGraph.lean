/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FiniteTransferGraph

/-! # Tests for graphs as finite correspondences -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

namespace MathlibExtTest.AlgebraicGeometry.FiniteTransferGraph

variable {k : Type} [Field k] {U X : SmoothScheme k} (f : U ⟶ X)

-- Projection recovers the source component, so no other summand contributes at its generator.
example (z : irreducibleComponents U.scheme.left) :
    graphCycle (finite_correspondence_graph_system k) f
      ((finite_correspondence_graph k U X f).image z) = 1 := by
  let D := finite_correspondence_graph k U X f
  let p : productScheme U X ⟶ U.scheme.left := pullback.fst U.scheme.hom X.scheme.hom
  have hfst : graphMap f ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
  have proj (w : irreducibleComponents U.scheme.left) :
      closure (p '' (D.image w).support) = w.1 := by
    rw [D.image_eq, closure_image_closure p.continuous, Set.image_singleton,
      ← Scheme.Hom.comp_apply, hfst]
    exact w.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ w.2)
  change D.cycle (D.image z) = 1
  unfold GraphGeometry.cycle
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single z]
  · exact Finsupp.single_eq_same
  · intro w _ hw
    apply Finsupp.single_eq_of_ne'
    intro heq
    apply hw
    apply Subtype.ext
    rw [← proj w, ← proj z, heq]
  · simp

-- The empty source has no components and contributes the zero correspondence.
example [IsEmpty U.scheme.left] : graphCycle (finite_correspondence_graph_system k) f = 0 := by
  have : IsEmpty (irreducibleComponents U.scheme.left) :=
    ⟨fun z => isEmptyElim z.2.1.genericPoint⟩
  simp [graphCycle, GraphGeometry.cycle]

end MathlibExtTest.AlgebraicGeometry.FiniteTransferGraph
