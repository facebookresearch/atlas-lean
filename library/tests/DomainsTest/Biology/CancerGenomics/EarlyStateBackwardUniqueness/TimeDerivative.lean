/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.TimeDerivative

open MeasureTheory Set L2Slices
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} (ho : IsOpen Ω) {T : ℝ} (hT : 0 < T)
    {u : ℝ → E n → ℝ} (hu : IsL2Continuous Ω T u) (hd : HasL2TimeDeriv Ω T u) :
    ∃ v : ℝ → Lp ℝ 2 (volume.restrict Ω),
      pack (volume.restrict Ω) (u T) - pack (volume.restrict Ω) (u 0) = ∫ t in 0..T, v t := by
  obtain ⟨v, _, h⟩ := hd.exists_path ho hT hu
  exact ⟨v, h 0 (left_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le)⟩
