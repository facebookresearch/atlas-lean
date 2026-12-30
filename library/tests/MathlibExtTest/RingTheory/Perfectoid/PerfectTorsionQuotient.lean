/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Perfectoid.PerfectTorsionQuotient

/-!
# Tests for power torsion

There is no `1`-power torsion and everything is `0`-power torsion.
-/

public section

namespace MathlibExtTest.RingTheory.Perfectoid.PerfectTorsionQuotient

open MathlibExt.RingTheory.Perfectoid.PerfectTorsionQuotient.Internal

example {A : Type*} [CommRing A] : torsionIdeal (1 : A) = ⊥ := by
  ext x
  rw [mem_torsionIdeal_iff]
  simp

example {A : Type*} [CommRing A] : torsionIdeal (0 : A) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (mem_torsionIdeal_iff.mpr ⟨1, by simp⟩)

end MathlibExtTest.RingTheory.Perfectoid.PerfectTorsionQuotient
