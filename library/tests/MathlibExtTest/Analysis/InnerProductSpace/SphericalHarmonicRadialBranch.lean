/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.SphericalHarmonicRadialBranch

/-! # Tests for the decaying radial branch of a spherical harmonic -/

open Laplacian MathlibExt.Analysis.InnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.SphericalHarmonicRadialBranch

-- Away from the origin, the decaying field of the numerator `xy` is `xy / |x| ^ 5`.
example (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    ‖x‖ ^ (-(2 : ℤ) - 1) * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x))
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) =
      x 0 * x 1 / ‖x‖ ^ 5 := by
  have h := (exterior_radial_branch_sphericalHarmonic.2.1
    ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1)) x hx).2
  simpa using h

-- The numerator `x ^ 2 - y ^ 2` is harmonic.
example (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) => MvPolynomial.eval (WithLp.ofLp y)
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ)) x = 0 :=
  ((exterior_radial_branch_sphericalHarmonic.2.2 _ rfl).1 3).2 x

-- The five degree-two exterior fields are linearly independent.
example : LinearIndependent ℝ fun (i : Fin 5) (x : EuclideanSpace ℝ (Fin 3)) =>
    MvPolynomial.eval (WithLp.ofLp x)
      (![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2,
        MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2] i : MvPolynomial (Fin 3) ℝ) / ‖x‖ ^ 5 :=
  (exterior_radial_branch_sphericalHarmonic.2.2 _ rfl).2.2.2.2.1

-- The exterior field `xy / |x| ^ 5` tends to zero at infinity.
example : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) =>
    MvPolynomial.eval (WithLp.ofLp x)
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) / ‖x‖ ^ 5)
    (Filter.cocompact _) (nhds 0) :=
  ((exterior_radial_branch_sphericalHarmonic.2.2 _ rfl).2.2.2.1 0).2

end MathlibExtTest.Analysis.InnerProductSpace.SphericalHarmonicRadialBranch
