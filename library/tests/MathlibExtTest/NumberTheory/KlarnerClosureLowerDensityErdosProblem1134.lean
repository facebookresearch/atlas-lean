/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KlarnerClosureLowerDensityErdosProblem1134

open MathlibExt.NumberTheory.KlarnerClosureLowerDensityErdosProblem1134Wanted

/-- The refutation pins the lower density of the Klarner set to exactly `0`. -/
example : klarnerSet.lowerDensity = 0 :=
  le_antisymm (le_of_not_gt klarnerSetPositiveLowerDensity_refuted)
    (Set.lowerDensity_nonneg _)

/-- The Klarner set is nonempty: its images of `1` under the three maps lie in it, so the
refutation is not about the empty set. -/
example : 3 ∈ klarnerSet ∧ 4 ∈ klarnerSet ∧ 7 ∈ klarnerSet :=
  ⟨Set.mem_sInter.mpr fun _ h ↦ (h.2 1 h.1).1,
    Set.mem_sInter.mpr fun _ h ↦ (h.2 1 h.1).2.1,
    Set.mem_sInter.mpr fun _ h ↦ (h.2 1 h.1).2.2⟩

/-- A two-step element: `43 = 6 * 7 + 1` with `7 = 6 * 1 + 1`. -/
example : 43 ∈ klarnerSet :=
  Set.mem_sInter.mpr fun _ h ↦ (h.2 7 (h.2 1 h.1).2.2).2.2

/-- Every set of naturals with positive lower density differs from the Klarner set. -/
example (S : Set ℕ) (hS : 0 < S.lowerDensity) : S ≠ klarnerSet := by
  rintro rfl
  exact klarnerSetPositiveLowerDensity_refuted hS
