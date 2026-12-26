/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Forcing

open MeasureTheory Set
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {d : Data n} {M A : ℝ} (hP : Control d.P M A)
    {φ : ℝ → E n → ℝ} (hu : MemL2Q d.Ω d.T φ)
    (hm : ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂volume.restrict d.Ω, |φ t x| ≤ M) :
    MemL2Q d.Ω d.T (fun t x => deriv d.P (φ t x) * φ t x) :=
  slope_mul (d := d) hu hP hm hu
