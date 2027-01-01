/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.CompetitionInducedDormancyBranching
import Mathlib.Tactic.NormNum

/-!
# Tests for competition-induced dormancy branching

At `a = b = 1` and `p = 2`, the singular trait is attracting and dormancy gives mutant curvature
`1/4`. These parameters lie outside the strict no-dormancy branching range. The tests also cover
branching with narrower competition and no dormancy, and convergence from a nonzero resident
when the mutant curvature is negative.
-/

open WantedExt.Biology.CompetitionInducedDormancyBranchingWanted
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
open MeasureTheory Filter Topology

private theorem equal_widths :
    syy (invasionFitness 1 1 (1 / 2 ^ 2)) 0 0 = 1 / 4 ∧
      BranchesLocally 1 1 (1 / 2 ^ 2) 1 1 0 := by
  obtain ⟨_, hcurv, ⟨δ, hδ, _, hnear⟩, _⟩ :=
    branching_of_competition_induced_dormancy 1 1 2 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcurv.trans (by norm_num), (hnear 0 (by simpa using hδ)).2.2 (by norm_num)⟩

example : 1 ∉ {a : ℝ | 0 < a ∧ 0 < 1 / a ^ 2 - 1 / (1 : ℝ) ^ 2} ∧
    1 ∈ {a : ℝ | 0 < a ∧ 0 < 1 / a ^ 2 - 1 / (1 : ℝ) ^ 2 + 1 / (2 : ℝ) ^ 2} := by
  norm_num

example : ∃ δ > 0, ∀ x : ℝ, |x| < δ → BranchesLocally 1 (1 / 2) 0 1 1 x := by
  have h := branching_of_competition_induced_dormancy 1 (1 / 2) 2 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2.2.2.1 (by norm_num)

example : ∃ x : ℝ, 0 < x ∧ ∃ c : ℝ → ℝ,
    IsCanonicalTrajectory 1 2 (1 / 2 ^ 2) 1 1 x c ∧ Tendsto c atTop (𝓝 0) := by
  obtain ⟨_, _, ⟨δ, hδ, _, hnear⟩, _⟩ :=
    branching_of_competition_induced_dormancy 1 2 2 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hhalf : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  obtain ⟨⟨c, hc⟩, hconv, _⟩ := hnear (δ / 2) hhalf
  exact ⟨δ / 2, half_pos hδ, c, hc, hconv c hc⟩

attribute [local instance] instTraitListMeasurableSpace

/-- At the equal-width boundary there are positive scales and an actual branching path law. -/
example : ∃ η > 0, ∃ ε > 0, ∃ P : Measure (ℕ → List ℝ),
    IsPolymorphicEvolutionSequence P 1 1 (1 / 2 ^ 2) 1 1 ε 0 ∧ P {z | Branches η z} = 1 := by
  obtain ⟨η₀, hη₀, H⟩ := equal_widths.2
  obtain ⟨ε₀, hε₀, h⟩ := H (η₀ / 2) (half_pos hη₀) (half_lt_self hη₀)
  have hmin : 0 < min ε₀ 1 := lt_min hε₀ one_pos
  obtain ⟨⟨P, hP⟩, hall⟩ := h (min ε₀ 1 / 2) (half_pos hmin) (half_lt_self hmin)
  exact ⟨η₀ / 2, half_pos hη₀, min ε₀ 1 / 2, half_pos hmin, P, hP, hall P hP⟩

example : ¬ Branches 1 (fun _ => [0]) := by
  rintro ⟨_, _, _, _, htwo, _⟩
  simp at htwo
