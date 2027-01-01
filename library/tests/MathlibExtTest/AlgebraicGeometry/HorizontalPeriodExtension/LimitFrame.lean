/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.LimitFrame

/-! # Uniqueness at zero for two locally framed families agreeing near the puncture -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {k m : ℕ} {U V : ℂ → Submodule ℂ F} (hu : FramedAt k U 0) (hv : FramedAt m V 0)
    (he : Filter.EventuallyEq (nhdsWithin (0 : ℂ) {0}ᶜ) U V) : U 0 = V 0 :=
  le_antisymm (hu.le_zero hv (he.mono fun _ h => h.le))
    (hv.le_zero hu (he.mono fun _ h => h.ge))

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
