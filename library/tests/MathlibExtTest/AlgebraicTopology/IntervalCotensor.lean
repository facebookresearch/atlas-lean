/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.IntervalCotensor
import MathlibExt.AlgebraicTopology.SimplicialSet.FreePathFibration

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open SSet SSet.IntervalCylinder
open scoped Simplicial

universe u

-- Currying the interval projection gives the universal edge, with the expected vertices.
example (A : SSet.{u}) (b : Fin 2) :
    curry (fst Δ[1] A) ≫ evalAt (vertex b) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm b) := by
  rw [comp_evalAt, uncurry_curry]
  rfl

-- A prescribed pair of edges and a lifted horn have a path lift.
example (X : SSet.{u}) [KanComplex X] (b : Fin 2) :
    HasLiftingProperty (horn 1 b).ι (prod.lift (evalAt (vertex 0) X) (evalAt (vertex 1) X)) :=
  SSet.FreePath.endpoints_fibration X _ (modelCategoryQuillen.horn_ι_mem_J _ _)
