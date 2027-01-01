/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.IteratedCoordinatePartials
import Mathlib.Analysis.Calculus.ContDiff.Operations

open MetaMathlibExt Set Metric

private abbrev Plane := Fin 2 → ℝ
private def cubic (x : Plane) : ℝ := x 0 ^ 2 * x 1
private lemma cubic_smooth (r : ℕ) : ContDiff ℝ r cubic := by unfold cubic; fun_prop

-- Order zero does not change a function, even in dimension zero.
example (f : (Fin 0 → ℝ) → ℝ) : coordinatePartials f [] = f := rfl

-- On an open ball the mixed second derivative of the cubic is continuously differentiable.
example : ContDiffOn ℝ 1 (coordinatePartials cubic [0, 1]) (ball (0 : Plane) 1) :=
  contDiffOn_coordinatePartials isOpen_ball [0, 1] 1 (cubic_smooth 3).contDiffOn

-- The next derivative is genuine at the origin, not just the unspecified value of a missing one.
example : HasDerivAt (fun t : ℝ => coordinatePartials cubic [0, 1]
    ((0 : Plane) + t • Pi.single 0 1)) (coordinatePartials cubic [0, 0, 1] 0) 0 :=
  hasDerivAt_coordinatePartials_axis isOpen_ball [0, 1] 0 (cubic_smooth 3).contDiffOn
    (mem_ball_self (by norm_num : (0 : ℝ) < 1))

-- A third-order permutation moves the distinct coordinate past two copies of the repeated one.
example {x : Plane} (hx : x ∈ ball (0 : Plane) 1) :
    coordinatePartials cubic [1, 0, 0] x = coordinatePartials cubic [0, 0, 1] x := by
  have hp : ([1, 0, 0] : List (Fin 2)).Perm [0, 0, 1] :=
    (List.Perm.swap 0 1 [0]).trans ((List.Perm.swap 0 1 []).cons 0)
  exact coordinatePartials_perm isOpen_ball hp (cubic_smooth 3).contDiffOn hx

-- On the unit ball a mixed second partial of the cubic is a value of its second Fréchet
-- derivative.
example {x : Plane} (hx : x ∈ ball (0 : Plane) 1) :
    partialDeriv (partialDeriv cubic 1) 0 x =
      fderiv ℝ (fderiv ℝ cubic) x (Pi.single 0 1) (Pi.single 1 1) :=
  two_partials isOpen_ball (cubic_smooth 2).contDiffOn 1 0 hx
