/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EllipticCurve.SelmerUnramified

/-!
# Tests for classes unramified outside a set of places
-/

namespace MathlibExtTest.AlgebraicGeometry.EllipticCurve.SelmerUnramified

open IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
  (W : WeierstrassCurve K) (n : ℕ)

-- With every finite place in `S`, no condition is imposed, so every class is unramified outside
-- `S`.
example : W.unramifiedOutside n Set.univ = ⊤ := by
  ext c
  simp [WeierstrassCurve.mem_unramifiedOutside_iff]

-- Enlarging `S` removes conditions, so the subgroup grows.
example {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    W.unramifiedOutside n S ≤ W.unramifiedOutside n T := by
  intro c hc
  rw [WeierstrassCurve.mem_unramifiedOutside_iff] at hc ⊢
  exact fun v hv => hc v fun hS => hv (h hS)

-- The zero class is unramified outside every set of places.
example (S : Set (HeightOneSpectrum (𝓞 K))) : (0 : _) ∈ W.unramifiedOutside n S :=
  zero_mem _

end MathlibExtTest.AlgebraicGeometry.EllipticCurve.SelmerUnramified
