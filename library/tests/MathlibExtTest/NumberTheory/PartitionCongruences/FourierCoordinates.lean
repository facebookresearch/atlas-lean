/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.FourierCoordinates

/-!
# A finite recovery test at level eleven
-/

open MathlibExt.PartitionCongruences UpperHalfPlane PowerSeries Finset

example (S : Subring ℂ) (F : ℕ → ℍ → ℂ) (A : ℕ → ℂ⟦X⟧) (h : Family S 11 F A)
    (c : ℕ → ℂ) (hc : ∀ i ∈ Icc 2 6, degree 11 i ≤ 4 →
      ∑ j ∈ Icc 2 6, c j * coeff (degree 11 i) (A j) ∈ S) : c 6 ∈ S :=
  h.recover (m := 6) (d := 4) hc 6 (by decide) (by decide)

example (S : Subring ℂ) : coeff 5 (X ^ 5 * etaUnit 11 ^ 12) = 1 :=
  (Eleven.parameter S).pivot.lead
