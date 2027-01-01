/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantLowerBoundKhandhawitSriswasdi2009Holds

/-!
# Tests for the Khandhawit–Sriswasdi lower bound

Every convex universal cover has area strictly greater than 0.22749.
-/

namespace MathlibExtTest.Geometry.MoserConvexWormCoverConstantLowerBoundKhandhawitSriswasdi2009Holds

open MeasureTheory MoserConvexWormCoverConstant

example {Ω : Set ℂ} (hΩ : IsConvexUniversalCover Ω) :
    ENNReal.ofReal (22749 / 100000) < volume Ω := by
  have h : (227498 : ℝ) / 1000000 ≤ convexCoverAreaInfimum.toReal :=
    lowerBoundKhandhawitSriswasdi2009_holds
  have hlt : ENNReal.ofReal (22749 / 100000) < convexCoverAreaInfimum := by
    rw [← ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact hlt.trans_le (sInf_le ⟨Ω, hΩ, rfl⟩)

end MathlibExtTest.Geometry.MoserConvexWormCoverConstantLowerBoundKhandhawitSriswasdi2009Holds
