/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebraFunctor

/-!
# Tests for the shuffle DG algebra functor

Check the choice of algebra and the action of a simplicial morphism, both as a map
of complexes and on individual coefficients in every nonpositive degree.
-/

noncomputable section

open CategoryTheory HomologicalComplex
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted

namespace MathlibExtTest.SimplicialShuffleDGAlgebraFunctor

variable {k : Type*} [CommRing k] {A B : SAlg k}

example (A : SAlg k) : (simplicial_shuffle_dg_algebra_functor k).functor.obj A =
    (simplicial_shuffle_dg_algebra k A).1 := rfl

example (f : A ⟶ B) : ((simplicial_shuffle_dg_algebra_functor k).functor.map f).hom =
    (simplicial_shuffle_dg_algebra k A).2.complexIso.hom ≫ normalizedMap f ≫
      (simplicial_shuffle_dg_algebra k B).2.complexIso.inv := rfl

example (f : A ⟶ B) (p : ℕ) (x : (simplicial_shuffle_dg_algebra k A).1.X.X (-(p : ℤ))) :
    coefficient B p ((simplicial_shuffle_dg_algebra k B).2.complexIso.hom.f _
      (((simplicial_shuffle_dg_algebra_functor k).functor.map f).hom.f _ x)) =
        f.app (.op (.mk p)) (coefficient A p
          ((simplicial_shuffle_dg_algebra k A).2.complexIso.hom.f _ x)) := by
  let F := simplicial_shuffle_dg_algebra_functor k
  have h := congrArg (fun g ↦ g.f (-(p : ℤ)) x) (F.map_eq f)
  simp only [comp_f] at h
  exact (congrArg (coefficient B p) h).trans (coefficient_normalizedMap f p _)

end MathlibExtTest.SimplicialShuffleDGAlgebraFunctor
