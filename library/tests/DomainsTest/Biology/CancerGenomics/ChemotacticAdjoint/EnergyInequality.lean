/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.EnergyInequality

/-!
# Integrated gradient terms

Check the nonnegative sum of the three gradient terms on a half interval,
using the weights supplied by the homogeneous energy estimate.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

variable {Ω : Set (E 3)}
local notation "μ" => Measure.restrict volume (Ioo (0 : ℝ) 1)

example {w : Fields Ω 1} {D : Data Ω 1} (hw : Homogeneous D w)
    (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ X Y Z C : ℝ,
      (∀ᵐ t ∂μ, w.energy t + X * work w.dp t + Y * work w.dq t + Z * work w.dr t ≤
        C * later μ w.energy t) ∧
      0 ≤ X * later μ (work w.dp) (1 / 2) + Y * later μ (work w.dq) (1 / 2) +
        Z * later μ (work w.dr) (1 / 2) := by
  obtain ⟨X, Y, Z, C, hx, hy, hz, _, he⟩ := hw.estimate hΩ one_pos
  exact ⟨X, Y, Z, C, he, add_nonneg (add_nonneg
    (mul_nonneg hx ((work_integral _).2 _)) (mul_nonneg hy ((work_integral _).2 _)))
    (mul_nonneg hz ((work_integral _).2 _))⟩
