/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyCanonicalData
import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyCanonicalFrameIndependence

/-! Tests for the canonical data of a normal variety. -/

noncomputable section

open MathlibExt.AlgebraicGeometry.LogPairs
open WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

namespace MathlibExtTest.AlgebraicGeometry.LogPairDiscrepancyCanonicalData

universe u
variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- Even in dimension zero, the construction gives a nonzero rational form without
requiring a prime point. -/
theorem zero_dim_form (V : NormalVariety k 0) : ∃ η : RationalTopForms V, η ≠ 0 :=
  ⟨(canonical_data k 0 V).form, (canonical_data k 0 V).nonzero⟩

/-- A local generator can be chosen with nonzero image in the rational top forms. -/
theorem local_generator (V : NormalVariety k n) (p : PrimePoint V) :
    ∃ b : Module.Basis Unit (LocalRing V p.val) (LocalTopForms V p.val),
      localTopMap V p.val (b ()) ≠ 0 := by
  let c := (canonical_data k n V).frames p
  exact ⟨c.localBasis, c.normalized ▸ c.rationalBasis.ne_zero ()⟩

/-- Changing the frames of the constructed form preserves its finitely supported divisor. -/
theorem same_divisor (V : NormalVariety k n) (C : CanonicalData V)
    (h : C.form = (canonical_data k n V).form) :
    canonicalDivisor C = canonicalDivisor (canonical_data k n V) :=
  canonical_frame_independence k n V C _ h

end MathlibExtTest.AlgebraicGeometry.LogPairDiscrepancyCanonicalData
