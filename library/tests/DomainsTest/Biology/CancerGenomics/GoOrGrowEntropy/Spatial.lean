/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Spatial
import DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

/-!
# Fourth moments on the one-dimensional unit ball

A constant function tests the volume normalization and forces a lower bound on the
embedding constant even though its derivative vanishes everywhere.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
open DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

example : ∃ C ≥ (1 / 2 : ℝ), ∀ {u : E 1 → ℝ} {G : E 1 → E 1 →L[ℝ] ℝ},
    ContinuousOn u (closure ball1) → ContinuousOn G (closure ball1) →
    (∀ y ∈ ball1, HasFDerivAt u (G y) y) →
    (∫ x in ball1, u x ^ 4) ≤
      C * ((∫ x in ball1, u x ^ 2) ^ 2 + (∫ x in ball1, ‖G x‖ ^ 2) ^ 2) := by
  obtain ⟨C, _, h⟩ := isSmoothBoundedDomain_ball1.fourth_estimate (by decide)
  refine ⟨C, ?_, @h⟩
  have h₁ := h (u := fun _ => 1) (G := fun _ => 0) continuousOn_const continuousOn_const
    (fun x _ => hasFDerivAt_const (1 : ℝ) x)
  norm_num [integral_one_ball1, Measure.real, volume_ball1] at h₁
  linarith
