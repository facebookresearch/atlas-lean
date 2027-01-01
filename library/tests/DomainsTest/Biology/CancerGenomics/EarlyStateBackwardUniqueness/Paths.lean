/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Paths

open MeasureTheory Set
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} {T : ℝ} {f : ℝ → V Ω} (hf : IntegrableOn f (Ioo 0 T))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t ∈ graph Ω)
    (he : ∀ w ∈ graph Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T), inner ℝ (f t) w = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t = 0 := by
  refine graph_zero hf hg fun w hw θ _ => integral_eq_zero_of_ae ?_
  filter_upwards [he w hw] with t ht
  rw [ht, mul_zero, Pi.zero_apply]
