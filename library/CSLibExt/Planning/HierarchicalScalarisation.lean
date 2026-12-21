/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# Hierarchical achievement scalarisation

The three-objective hard scalarisation in Figure 1C of Häse, Roch and Aspuru-Guzik,
*Chimera: enabling hierarchy based multi-objective optimization for self-driving laboratories*,
Chemical Science 9 (2018), 7642–7655 (doi:10.1039/C8SC02239A). The cutoff is the relative
factor times the observed range (Eq. 1), with no translation by the minimum.
-/

@[expose] public section

namespace Cslib.Planning.Chimera

variable {X : Type*}

/-- One objective to be minimised, with its relative tolerance in $[0,1]$.
The observations at this stage are nonempty so the extrema are defined. -/
structure Stage (observations : Finset X) where
  nonempty : observations.Nonempty
  objective : X → ℝ
  relativeTolerance : Set.Icc (0 : ℝ) 1

namespace Stage

variable {observations : Finset X} (s : Stage observations)

/-- The minimum objective value on the observations entering this stage. -/
noncomputable def minimum : ℝ := by
  classical
  exact (observations.image s.objective).min' (s.nonempty.image _)

/-- The absolute tolerance: the relative factor times the difference between the maximum and
minimum objective values on the observations entering this stage. There is no additive offset. -/
noncomputable def absoluteTolerance : ℝ := by
  classical
  exact (s.relativeTolerance : ℝ) *
    ((observations.image s.objective).max' (s.nonempty.image _) - s.minimum)

/-- The observations that meet the stage's absolute tolerance, including points at equality. -/
noncomputable def eligible : Finset X := by
  classical
  exact observations.filter (fun x => s.objective x ≤ s.absoluteTolerance)

@[simp] theorem mem_eligible {x : X} :
    x ∈ s.eligible ↔ x ∈ observations ∧ s.objective x ≤ s.absoluteTolerance := by
  classical
  exact Finset.mem_filter

end Stage

/-- Three objectives in decreasing order of priority. Each later stage computes its extrema on
exactly the observations admitted by the preceding stage. The third stage need not admit any
observations. -/
structure Hierarchy (X : Type*) where
  observations : Finset X
  first : Stage observations
  second : Stage first.eligible
  third : Stage second.eligible

/-- The hard scalarisation of Figure 1C at an arbitrary query point. If a tolerance is missed,
return the first failing objective, shifted by the preceding stage's minimum when there is one.
If all three tolerances are met, return the first objective minus the third stage's minimum.

Source: Häse, Roch and Aspuru-Guzik, *Chimera*, Chemical Science 9 (2018), 7642–7655,
Figure 1C, doi:10.1039/C8SC02239A. -/
noncomputable def Hierarchy.scalarise (h : Hierarchy X) (x : X) : ℝ := by
  classical
  exact
    if h.first.objective x ≤ h.first.absoluteTolerance then
      if h.second.objective x ≤ h.second.absoluteTolerance then
        if h.third.objective x ≤ h.third.absoluteTolerance then
          h.first.objective x - h.third.minimum
        else h.third.objective x - h.second.minimum
      else h.second.objective x - h.first.minimum
    else h.first.objective x

namespace Hierarchy

variable (h : Hierarchy X) {x : X}

theorem scalarise_of_first_miss (h₀ : h.first.absoluteTolerance < h.first.objective x) :
    h.scalarise x = h.first.objective x := by
  simp [scalarise, not_le_of_gt h₀]

theorem scalarise_of_second_miss (h₀ : h.first.objective x ≤ h.first.absoluteTolerance)
    (h₁ : h.second.absoluteTolerance < h.second.objective x) :
    h.scalarise x = h.second.objective x - h.first.minimum := by
  simp [scalarise, h₀, not_le_of_gt h₁]

theorem scalarise_of_third_miss (h₀ : h.first.objective x ≤ h.first.absoluteTolerance)
    (h₁ : h.second.objective x ≤ h.second.absoluteTolerance)
    (h₂ : h.third.absoluteTolerance < h.third.objective x) :
    h.scalarise x = h.third.objective x - h.second.minimum := by
  simp [scalarise, h₀, h₁, not_le_of_gt h₂]

theorem scalarise_of_all_met (h₀ : h.first.objective x ≤ h.first.absoluteTolerance)
    (h₁ : h.second.objective x ≤ h.second.absoluteTolerance)
    (h₂ : h.third.objective x ≤ h.third.absoluteTolerance) :
    h.scalarise x = h.first.objective x - h.third.minimum := by
  simp [scalarise, h₀, h₁, h₂]

end Hierarchy

end Cslib.Planning.Chimera
