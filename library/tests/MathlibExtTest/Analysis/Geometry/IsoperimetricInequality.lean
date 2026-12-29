/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Geometry.IsoperimetricInequality
import Mathlib.Analysis.Normed.Module.Convex

open MeasureTheory Metric Set

namespace MathlibExtTest.Analysis.Geometry.IsoperimetricInequality

variable {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : Continuous g)
  (hclosed : Function.Periodic g 1) (hlip : ∃ K, LipschitzWith K g)
  (hrect : μH[1] (range g) ≠ ⊤) (hsimple : InjOn g (Ico 0 1))

include hcont hclosed hlip hrect hsimple

/-- A simple parametrisation of the unit circle attains the bound on the unit disk. -/
public theorem unitDisk (hcircle : range g = sphere 0 1) :
    4 * Real.pi * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal =
      (μH[1] (range g)).toReal ^ 2 := by
  have hfront : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = range g :=
    (frontier_ball _ one_ne_zero).trans hcircle.symm
  exact (MetaMathlibExt.isoperimetric_inequality hcont hclosed hlip hrect hsimple rfl rfl
    isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.mpr one_pos))
    isBounded_ball hfront).2.mpr ⟨0, 1, one_pos, hcircle⟩

/-- When the frontier is not a circle, the area bound is strict. -/
public theorem strict_of_not_circle {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen U) (hconn : IsConnected U) (hbdd : Bornology.IsBounded U)
    (hfront : frontier U = range g) (hne : ∀ c r, 0 < r → frontier U ≠ sphere c r) :
    4 * Real.pi * (volume U).toReal < (μH[1] (range g)).toReal ^ 2 := by
  obtain ⟨hle, heq⟩ := MetaMathlibExt.isoperimetric_inequality hcont hclosed hlip hrect hsimple
    rfl rfl hopen hconn hbdd hfront
  refine hle.lt_of_ne fun h ↦ ?_
  obtain ⟨c, r, hr, hc⟩ := heq.mp h
  exact hne c r hr (hfront.trans hc)

end MathlibExtTest.Analysis.Geometry.IsoperimetricInequality
