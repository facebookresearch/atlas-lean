/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OffDiagonalVanDerWaerdenGrowthAIMCombinatoricsProblem90

namespace MathlibExtTest.Combinatorics.OffDiagonalVanDerWaerdenGrowthAIMCombinatoricsProblem90

open MathlibExt.Combinatorics.OffDiagonalVanDerWaerdenGrowthAIMCombinatoricsProblem90Wanted

example (b : Bool) : ¬ HasMonochromaticAP (fun n ↦ decide (n % 4 < 2)) b 3 8 := by
  rintro ⟨a, d, ha, hd, hend, hmono⟩
  have h₀ := hmono 0 (by decide)
  have h₁ := hmono 1 (by decide)
  have h₂ := hmono 2 (by decide)
  cases b <;> simp at h₀ h₁ h₂ <;> omega

example : ∃ k ≥ 1, ∃ c : ℕ → Bool,
    ¬ HasMonochromaticAP c true 3 (7 * k ^ 3) ∧ ¬ HasMonochromaticAP c false k (7 * k ^ 3) := by
  classical
  refine Classical.byContradiction fun h ↦ ?_
  apply offDiagonalVanDerWaerdenPolynomial_refuted
  refine ⟨7, 3, fun k hk c ↦ ?_⟩
  by_cases hred : HasMonochromaticAP c true 3 (7 * k ^ 3)
  · exact Or.inl hred
  · exact Or.inr (Classical.byContradiction fun hblue ↦ h ⟨k, hk, c, hred, hblue⟩)

end MathlibExtTest.Combinatorics.OffDiagonalVanDerWaerdenGrowthAIMCombinatoricsProblem90
