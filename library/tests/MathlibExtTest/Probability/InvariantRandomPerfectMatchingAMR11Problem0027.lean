/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.InvariantRandomPerfectMatchingAMR11Problem0027
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Invariant random perfect matchings of the integer line
-/

namespace MathlibExtTest.Probability.InvariantRandomPerfectMatchingAMR11Problem0027

open MathlibExt.Probability.InvariantRandomPerfectMatchingAMR11Problem0027Wanted
open MeasureTheory

private abbrev step := Multiplicative.ofAdd (1 : ℤ)

example : ∃ μ : Measure (Sym2 (Multiplicative ℤ) → Bool), IsProbabilityMeasure μ ∧
    (∀ γ : Multiplicative ℤ, μ.map (shiftConfig γ) = μ) ∧
    ∀ᵐ ω ∂μ, ∃ M : (SimpleGraph.mulCayley (({step} : Finset _) : Set (Multiplicative ℤ))).Subgraph,
      M.IsPerfectMatching ∧ M.edgeSet = {e | ω e = true} := by
  have h : Subgroup.zpowers step = ⊤ := by
    apply (Subgroup.zpowers step).eq_top_iff'.mpr
    intro x
    exact ⟨x.toAdd, Multiplicative.toAdd.injective (by simp [step])⟩
  exact invariantRandomPerfectMatching_holds (Multiplicative ℤ) {step}
    (by simpa [Subgroup.zpowers_eq_closure] using h) inferInstance

end MathlibExtTest.Probability.InvariantRandomPerfectMatchingAMR11Problem0027
