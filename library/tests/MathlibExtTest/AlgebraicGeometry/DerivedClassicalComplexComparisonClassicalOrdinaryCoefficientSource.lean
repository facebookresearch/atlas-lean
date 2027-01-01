/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalOrdinaryCoefficientSource

/-!
# Moore coefficients over the rational product algebra

For any shuffle model over `ℚ`, the idempotent `(1, 0) : ℚ × ℚ` has a unique lift through
the degree-zero Moore coefficient map. The differentials from `-2` to `-1` and from `0` to `1`
both vanish.
-/

open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

-- The nonscalar idempotent (1, 0) has a unique lift through the actual Moore projection.
example (N : ShuffleAlgebraFunctor ℚ) :
    let A := CommAlgCat.of ℚ (ℚ × ℚ)
    ∃! x : (N.functor.obj (ordinaryAlgebras.obj A)).X.X 0,
      coefficient (ordinaryAlgebras.obj A) 0
        (((N.model (ordinaryAlgebras.obj A)).complexIso.hom.f 0).hom x) = (1, 0) := by
  intro A
  let C := classical_ordinary_coefficient_source ℚ N A
  refine ⟨C.degreeZero.symm (1, 0), ?_, ?_⟩
  · exact (C.degreeZero_eq _).symm.trans (C.degreeZero.apply_symm_apply _)
  · intro x hx
    exact C.degreeZero.eq_symm_apply.mpr ((C.degreeZero_eq x).trans hx)

-- Negative Moore degrees and positive extension degrees both vanish.
example (N : ShuffleAlgebraFunctor ℚ) :
    let A := CommAlgCat.of ℚ (ℚ × ℚ)
    (N.functor.obj (ordinaryAlgebras.obj A)).X.d (-2) (-1) = 0 ∧
      (N.functor.obj (ordinaryAlgebras.obj A)).X.d 0 1 = 0 := by
  intro A
  let C := classical_ordinary_coefficient_source ℚ N A
  exact ⟨(C.otherDegrees (-2) (by decide)).eq_of_src _ _,
    (C.otherDegrees 1 (by decide)).eq_of_tgt _ _⟩
