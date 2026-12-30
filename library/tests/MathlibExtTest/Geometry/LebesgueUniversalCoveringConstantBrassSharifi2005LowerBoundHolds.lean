/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LebesgueUniversalCoveringConstantBrassSharifi2005LowerBoundHolds

/-!
# Tests for the Brass–Sharifi lower bound

Every universal convex cover has area strictly greater than $0.83$.
-/

namespace MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantBrassSharifi2005LowerBoundHolds

open MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

example {Ω : Set Plane} (hΩ : IsUniversalConvexCover Ω) :
    ENNReal.ofReal 0.83 < planarArea Ω := by
  have hlower : ENNReal.ofReal 0.832 ≤ lebesgueUniversalCoveringConstant :=
    brassSharifi2005LowerBound_holds
  have harea : lebesgueUniversalCoveringConstant ≤ planarArea Ω :=
    sInf_le ⟨Ω, hΩ, rfl⟩
  have hstrict : ENNReal.ofReal 0.83 < ENNReal.ofReal 0.832 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact hstrict.trans_le (hlower.trans harea)

end MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantBrassSharifi2005LowerBoundHolds
