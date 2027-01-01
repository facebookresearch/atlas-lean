/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.SingularPrism

open CategoryTheory SSet MonoidalCategory IntervalRealization
open scoped Simplicial

-- A stationary cylinder agrees with the original singular simplex at both ends.
example {X : SSet} {T : TopCat} (f : X ⟶ TopCat.toSSet.obj T) {n : ℕ}
    (x : X _⦋n⦌) (p : Point n) :
    let H := CartesianMonoidalCategory.fst X (Δ[1] : SSet) ≫ f
    let g := TopCat.toSSetObjEquiv _ _ ((singularPrism H).app _ x) p
    g 0 = g 1 := by
  intro H g
  exact (singularPrism_zero H x p).trans (singularPrism_one H x p).symm
