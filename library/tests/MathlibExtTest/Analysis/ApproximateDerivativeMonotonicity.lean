/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ApproximateDerivativeMonotonicity
import Mathlib.Tactic.Linarith

/-!
# Ward's criterion for the identity function

The exceptional sets are empty on sufficiently small intervals, and the difference quotient
is one at every positive increment.
-/

open Set Filter MeasureTheory MathlibExt.Analysis.ScottishBook157Wanted
open scoped Topology

namespace MathlibExtTest.Analysis.ApproximateDerivativeMonotonicity

/-- Ward's criterion applies to the identity, whose difference quotient is one. -/
public theorem identity_monotone : Monotone (fun x : ℝ ↦ x) := by
  apply wardApproximatelyContinuousPositiveDerivMonotone
  · intro x ε hε
    apply Tendsto.congr' _ tendsto_const_nhds
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨ε, hε, ?_⟩
    intro δ hδ
    have hempty : {y : ℝ | ε ≤ |y - x|} ∩ Ioo (x - δ) (x + δ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy, hlo, hhi⟩
      change ε ≤ |y - x| at hy
      exact hy.not_gt (abs_lt.mpr ⟨by linarith [hδ.2], by linarith [hδ.2]⟩)
    simp [hempty]
  · intro x
    refine ⟨1 / 2, by norm_num, 1, zero_lt_one, ?_⟩
    intro δ hδ
    refine ⟨δ, hδ, le_rfl, ?_⟩
    have hfull : {h | h ∈ Ioc 0 δ ∧ 1 / 2 < ((x + h) - x) / h} = Ioc 0 δ := by
      ext h
      exact ⟨And.left, fun hh ↦ ⟨hh, by simp [div_self hh.1.ne']; norm_num⟩⟩
    rw [hfull, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hδ.le, div_self hδ.ne']

end MathlibExtTest.Analysis.ApproximateDerivativeMonotonicity
