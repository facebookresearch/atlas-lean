/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.ElevenPoleBasis

/-!
# Tests of the level eleven basis

The third Fourier pivot is a cancellation. The next two Fourier degrees
are in the opposite order from the pole degrees.
-/

open PowerSeries MathlibExt.PartitionCongruences MathlibExt.PartitionCongruences.Eleven

example {x y : ℚ⟦X⟧}
    (hx : X ^ 6 ∣ x - (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5))
    (hy : X ^ 6 ∣ y - (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5))
    (he : equation x y = 0) :
    Pivot ⊤ 3 (x ^ 2 - y) ∧ Pivot ⊤ 5 (X ^ 5 : ℚ⟦X⟧) ∧ Pivot ⊤ 4 (X ^ 4 : ℚ⟦X⟧) := by
  have h := fourier_pivots (S := ⊤) (t := 1) (r := 1) hx hy he
    (mem_seriesOver.mpr fun _ ↦ trivial) (one_mem _) (one_mem _) (map_one _) (map_one _)
  simpa using h.2.2

example (S : Subring ℚ) :
    Pivot S 0 (1 - 11 * X : ℚ⟦X⟧) := by
  have h := fricke_pivots (S := S) (a := 1) (b := 1) (t := 1) (r := 1)
    (one_mem _) (one_mem _) (one_mem _) (one_mem _)
    (map_one _) (map_one _) (map_one _) (map_one _)
  simpa using h.2.2.1
