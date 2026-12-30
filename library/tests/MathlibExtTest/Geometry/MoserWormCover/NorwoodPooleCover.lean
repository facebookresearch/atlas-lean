/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserWormCover.NorwoodPooleCover
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for the Norwood–Poole cover

Some universal cover of area at most `0.260437` contains a copy of the straight unit arc. The bound
on the nonconvex worm cover constant is below `π / 12`, and it yields a universal cover of area less
than `0.2605` by itself.
-/

namespace MathlibExtTest.Geometry.MoserWormCover.NorwoodPooleCover

open MeasureTheory MoserConvexWormCoverConstant

example : nonconvexCoverNorwoodPoole2003 := nonconvexCoverNorwoodPoole2003_holds

example : nonconvexUpperBoundNorwoodPoole2003 := nonconvexUpperBoundNorwoodPoole2003_holds

-- The cover is a set of area at most `0.260437` which contains a copy of the straight unit arc.
example : ∃ Ω : Set ℂ, volume Ω ≤ ENNReal.ofReal 0.260437 ∧
    ∃ angle translation, ∀ t, move angle translation (straightUnitArc.path t) ∈ Ω := by
  obtain ⟨Ω, hΩ, ha⟩ := nonconvexCoverNorwoodPoole2003_holds
  exact ⟨Ω, ha.trans (ENNReal.ofReal_le_ofReal (by norm_num)), hΩ.2 straightUnitArc⟩

-- The statement is the inequality between real numbers that its name announces.
example : nonconvexWormCoverConstant ≤ 0.260437 :=
  le_of_le_of_eq nonconvexUpperBoundNorwoodPoole2003_holds (by norm_num)

-- The bound is strictly below `π / 12 > 0.2617`.
example : nonconvexWormCoverConstant < Real.pi / 12 :=
  lt_of_le_of_lt nonconvexUpperBoundNorwoodPoole2003_holds (by linarith [Real.pi_gt_d4])

-- The bound on the infimum alone gives a universal cover of area below `0.2605`.
example : ∃ Ω : Set ℂ, IsUniversalCover Ω ∧ volume Ω < ENNReal.ofReal (2605 / 10000) := by
  have hreal : coverAreaInfimum.toReal < 2605 / 10000 := by
    have h : nonconvexWormCoverConstant ≤ 2604370 / 10000000 :=
      nonconvexUpperBoundNorwoodPoole2003_holds
    unfold nonconvexWormCoverConstant at h
    linarith
  have h : coverAreaInfimum < ENNReal.ofReal (2605 / 10000) := by
    rw [← ENNReal.ofReal_toReal coverAreaInfimum_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal
  obtain ⟨a, ⟨Ω, hΩ, rfl⟩, ha⟩ := sInf_lt_iff.mp h
  exact ⟨Ω, hΩ, ha⟩

end MathlibExtTest.Geometry.MoserWormCover.NorwoodPooleCover
