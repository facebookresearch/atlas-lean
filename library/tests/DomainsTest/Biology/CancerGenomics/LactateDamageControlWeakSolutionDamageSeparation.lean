/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.LactateDamageControlWeakSolutionDamageSeparation

/-!
# Uniform distance of damage from the endpoints

The separation interval gives a single positive margin for both endpoints and all solutions
with the same control bound.
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open WantedExt.Biology.CancerGenomics.LactateDamageControlWanted (weakSolution_damage_separation)

example (P : Model 2) (hP : P.Hypotheses) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ (χ : (ℝ → E 2 → ℝ) × (ℝ → E 2 → ℝ)) (s : State 2),
        P.ControlBound 1 χ → P.IsWeakSolution χ s →
          ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier),
            ε ≤ min (s.z y.1 y.2) (1 - s.z y.1 y.2) := by
  obtain ⟨a, b, ha, hab, hb, hsolutions⟩ := weakSolution_damage_separation P hP 1
  refine ⟨min a (1 - b), lt_min ha (sub_pos.mpr hb), ?_, ?_⟩
  · by_cases h : a ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  · intro χ s hχ hs
    filter_upwards [hsolutions χ s hχ hs] with y hy
    exact le_min ((min_le_left _ _).trans hy.1)
      ((min_le_right _ _).trans (sub_le_sub_left hy.2 1))
