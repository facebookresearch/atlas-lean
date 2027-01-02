/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Limits

/-!
# Simultaneous limits on a fixed cylinder

Specialize all three boundedness conclusions to a common limit on the unit ball.
-/

open MeasureTheory Set Metric Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

local notation "Ω" => ball (0 : E 3) 1

example (D : Data Ω 1) :
    ∃ (L : Ultrafilter ℕ) (R : ℕ → Run D) (w : Fields Ω 1), Limits L R w ∧
      MemLp (⇑w.p) ⊤ (volume.restrict (cylinder Ω 1)) ∧
      MemLp (⇑w.r) ⊤ (volume.restrict (cylinder Ω 1)) ∧
      ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 1), ∫ x in Ω, w.q (x, t) ^ 2 ≤ C := by
  obtain ⟨L, R, w, hw⟩ := exists_limits D one_pos
  have ho := hw.outer_bound isSmoothBoundedDomain_ball one_pos
  rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ⟨L, R, w, hw, ho.1, ho.2, hw.middle_bound⟩
