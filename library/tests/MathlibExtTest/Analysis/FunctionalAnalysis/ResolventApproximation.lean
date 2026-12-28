/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.ResolventApproximation

open scoped ZeroAtInfty
open WantedExt.Analysis.ResolventApproximationWanted

namespace MathlibExtTest.Analysis.FunctionalAnalysis.ResolventApproximation

-- Empty closed set boundary case `K = ∅`: every `ε > 0` admits an approximation.
example (ε : ℝ) (hε : 0 < ε) (f : C₀((∅ : Set ℝ), ℂ)) :
    let r : (∅ : Set ℝ) → ℂ := fun x => (((x : ℝ) : ℂ) - Complex.I)⁻¹
    ∃ S : Finset (ℕ × ℕ), ∃ c : ℕ × ℕ → ℂ,
      (∀ p ∈ S, 0 < p.1 + p.2) ∧
      ∃ g : C₀((∅ : Set ℝ), ℂ),
        (∀ x : (∅ : Set ℝ), g x = ∑ p ∈ S, c p * r x ^ p.1 * star (r x) ^ p.2) ∧
        ‖f - g‖ < ε :=
  exists_resolvent_polynomial_approx ∅ isClosed_empty Complex.I (by simp) f ε hε

-- Noncompact case `K = Set.univ` with `z = i` and the zero function.
example :
    let r : ↥(Set.univ : Set ℝ) → ℂ := fun x => (((x : ℝ) : ℂ) - Complex.I)⁻¹
    ∃ S : Finset (ℕ × ℕ), ∃ c : ℕ × ℕ → ℂ,
      (∀ p ∈ S, 0 < p.1 + p.2) ∧
      ∃ g : C₀((Set.univ : Set ℝ), ℂ),
        (∀ x : (Set.univ : Set ℝ), g x = ∑ p ∈ S, c p * r x ^ p.1 * star (r x) ^ p.2) ∧
        ‖(0 : C₀((Set.univ : Set ℝ), ℂ)) - g‖ < 1 := by
  refine exists_resolvent_polynomial_approx Set.univ isClosed_univ Complex.I ?_ 0 1 (by norm_num)
  rintro ⟨x, -, hx⟩
  have := congrArg Complex.im hx
  simp at this

-- Compact non-empty set `K = [0, 1]` with `z = -1` (real point outside `K`).
example (f : C₀(Set.Icc (0 : ℝ) 1, ℂ)) :
    let r : Set.Icc (0 : ℝ) 1 → ℂ := fun x => (((x : ℝ) : ℂ) - (-1 : ℂ))⁻¹
    ∃ S : Finset (ℕ × ℕ), ∃ c : ℕ × ℕ → ℂ,
      (∀ p ∈ S, 0 < p.1 + p.2) ∧
      ∃ g : C₀(Set.Icc (0 : ℝ) 1, ℂ),
        (∀ x : Set.Icc (0 : ℝ) 1, g x = ∑ p ∈ S, c p * r x ^ p.1 * star (r x) ^ p.2) ∧
        ‖f - g‖ < 1 / 10 := by
  refine exists_resolvent_polynomial_approx (Set.Icc 0 1) isClosed_Icc (-1 : ℂ) ?_ f
    (1 / 10) (by norm_num)
  rintro ⟨x, ⟨hx0, _⟩, hx⟩
  have hre := congrArg Complex.re hx
  simp at hre
  linarith

end MathlibExtTest.Analysis.FunctionalAnalysis.ResolventApproximation
