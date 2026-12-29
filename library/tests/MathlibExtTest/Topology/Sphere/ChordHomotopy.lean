/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.ChordHomotopy
import Mathlib.Tactic

open AlgebraicTopology.SphereCoincidence
open scoped unitInterval

noncomputable section

-- Product norm (the maximum), not the Euclidean norm: the midpoint of the normalized chord
-- between the two coordinate units is the corner (1,1) of the unit square.
private abbrev S := Metric.sphere (0 : ℝ × ℝ) 1
private def x : S := ⟨(1, 0), mem_sphere_zero_iff_norm.mpr (by norm_num [Prod.norm_def])⟩
private def y : S := ⟨(0, 1), mem_sphere_zero_iff_norm.mpr (by norm_num [Prod.norm_def])⟩
private def f := ContinuousMap.const PUnit.{1} x
private def g := ContinuousMap.const PUnit.{1} y
private lemma distinct (z : PUnit.{1}) : g z ≠ -f z := by
  intro h
  have : (0 : ℝ) = -1 := congrArg (fun v : S ↦ v.val.1) h
  norm_num at this

example : ((chordHomotopyRel f g distinct (⟨1 / 2, by constructor <;> norm_num⟩, PUnit.unit) : S) :
    ℝ × ℝ) = (1, 1) := by
  rw [chordHomotopyRel_apply]
  change NormedSpace.normalize
    ((1 - 1 / 2 : ℝ) • ((1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • ((0, 1) : ℝ × ℝ)) = _
  norm_num [NormedSpace.normalize, Prod.norm_def, Prod.smul_mk, Prod.mk_add_mk, Real.norm_eq_abs]

end
