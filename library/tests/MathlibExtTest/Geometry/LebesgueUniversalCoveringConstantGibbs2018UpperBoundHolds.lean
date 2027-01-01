/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LebesgueUniversalCoveringConstantGibbs2018UpperBoundHolds

/-!
# Tests for Gibbs's upper bound on Lebesgue's universal covering constant

The bound is used to find a universal convex cover of small area, compare the constant with two
earlier decimal bounds, and show any set of area `√3 / 2` admits a smaller universal convex cover.
-/

namespace MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantGibbs2018UpperBoundHolds

open MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

-- Some universal convex cover has area below the next larger decimal with ten digits.
example : ∃ Ω : Set Plane, IsUniversalConvexCover Ω ∧
    planarArea Ω < ENNReal.ofReal 0.8440935945 := by
  have hlt : lebesgueUniversalCoveringConstant < ENNReal.ofReal 0.8440935945 :=
    gibbs2018UpperBound_holds.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  obtain ⟨_, ⟨Ω, hΩ, rfl⟩, harea⟩ := sInf_lt_iff.1 hlt
  exact ⟨Ω, hΩ, harea⟩

-- The constant is strictly below both `0.844115297128419059` and `0.844137708398`.
example : lebesgueUniversalCoveringConstant < ENNReal.ofReal 0.844115297128419059 ∧
    lebesgueUniversalCoveringConstant < ENNReal.ofReal 0.844137708398 :=
  ⟨gibbs2018UpperBound_holds.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)),
    gibbs2018UpperBound_holds.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))⟩

-- Any set of area `√3 / 2` has strictly larger area than some universal convex cover.
example {Ω : Set Plane} (hΩ : planarArea Ω = ENNReal.ofReal (Real.sqrt 3 / 2)) :
    ∃ Ω' : Set Plane, IsUniversalConvexCover Ω' ∧ planarArea Ω' < planarArea Ω := by
  have hsqrt : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt : lebesgueUniversalCoveringConstant < planarArea Ω := by
    rw [hΩ]
    exact gibbs2018UpperBound_holds.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨_, ⟨Ω', hΩ', rfl⟩, harea⟩ := sInf_lt_iff.1 hlt
  exact ⟨Ω', hΩ', harea⟩

end MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantGibbs2018UpperBoundHolds
