/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polytope.FaceNumbersUpperBoundTheorem
import MathlibExt.Geometry.Polytope.GaleEvenness

/-!
# Tests for the face number bound

The facet bound specializes to a tetrahedron and to any five-polytope with eight vertices.
-/

open MathlibExt.Geometry.Polytope
open MathlibExt.Geometry.Polytope.FaceNumbersWanted
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
open UpperBoundSimplicialSpheresProblem (cyclicPolytopeFaceCount)

namespace MathlibExtTest.Geometry.Polytope.FaceNumbersUpperBoundTheorem

private noncomputable def parameters (d : ℕ) (i : Fin (d + 1)) : ℝ := i.val

private theorem parameters_injective (d : ℕ) : Function.Injective (parameters d) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)

example : faceNumber (cyclicVertices 3 (parameters 3)) 2 ≤ 4 := by
  have h := upper_bound_theorem (cyclicVertices 3 (parameters 3))
    (dim_cyclicSimplex (parameters_injective 3)) (m := 4) (k := 2)
    (faceNumber_cyclicSimplex (parameters_injective 3) 0) (by decide)
  exact h.trans_eq (by decide : cyclicPolytopeFaceCount 4 3 2 = 4)

example {n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin n))) (hd : dim s = 5)
    (hm : faceNumber s 0 = 8) : faceNumber s 4 ≤ 20 := by
  exact (upper_bound_theorem s hd hm (k := 4) (by decide)).trans_eq
    (by decide : cyclicPolytopeFaceCount 8 5 4 = 20)

end MathlibExtTest.Geometry.Polytope.FaceNumbersUpperBoundTheorem
