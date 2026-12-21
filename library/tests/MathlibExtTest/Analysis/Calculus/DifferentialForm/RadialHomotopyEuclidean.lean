/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.DifferentialForm.RadialHomotopyEuclidean

@[expose] public section

open Set Metric TopologicalSpace DifferentialForm
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms

namespace MathlibExtTest.Analysis.Calculus.DifferentialForm.RadialHomotopyEuclidean

/-- Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The open unit ball of `Space`. -/
noncomputable def unitBall : Opens Space := ⟨ball 0 1, isOpen_ball⟩

theorem starConvex_unitBall : StarConvex ℝ (0 : Space) (unitBall : Set Space) :=
  (convex_ball 0 1).starConvex (mem_ball_self one_pos)

-- On the unit ball of `ℝ³`, for a smooth `2`-form: the integral formula for the radial homotopy
-- centred at `0`, and the homotopy formula.
example {ω : RoughForm ℝ Space Space unitBall 2} (hω : IsSmooth ℝ Space Space ω) (x : unitBall)
    (v : Fin 1 → Space) :
    radialHomotopyOn 0 ω x v = ∫ t in (0 : ℝ)..1,
      t ^ 1 • extendByZero ω (0 + t • (x.val - 0)) (Matrix.vecCons (x.val - 0) v) :=
  (starConvex_unitBall.radialHomotopyOn_euclideanSpace hω).1 x v

example {ω : RoughForm ℝ Space Space unitBall 2} (hω : IsSmooth ℝ Space Space ω) :
    exteriorDerivative ℝ Space Space (radialHomotopyOn 0 ω) +
      radialHomotopyOn 0 (exteriorDerivative ℝ Space Space ω) = ω :=
  (starConvex_unitBall.radialHomotopyOn_euclideanSpace hω).2.2.1

end MathlibExtTest.Analysis.Calculus.DifferentialForm.RadialHomotopyEuclidean
