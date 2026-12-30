/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Problem
import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Verifier

/-!
# NP-completeness of clique for open rays

Use a dense formula to construct a two-page graph, then represent odd subdivisions of its
edges as the missing intersections of rays. The input verifier also handles parallel rays.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique

/-- **CLIQUE in ray intersection graphs is NP-complete.** Source: Garey and Johnson (1979),
[GT19]; NP-hardness, with the rays given by integer coordinates: Cabello, Cardinal and
Langerman (2013), Lemma 2.8 and Theorem 2.10; membership: a clique is a polynomial-time
checkable certificate. -/
public theorem rayIntersectionClique_npComplete :
    rayIntersectionCliqueDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L rayIntersectionCliqueDec := by
  refine ⟨Test.membership, fun L hL => ?_⟩
  exact (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard L hL).trans
    Build.hardness

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique
