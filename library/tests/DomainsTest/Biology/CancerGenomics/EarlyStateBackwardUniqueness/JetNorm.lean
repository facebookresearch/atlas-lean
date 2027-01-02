/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.JetNorm

open MeasureTheory L2Slices Set
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    {m : E n → ℝ} (hm : MemLp m 2 (volume.restrict Ω)) :
    J Ω (pack (volume.restrict Ω) (fun x => (0 : ℝ) * m x)) = 0 := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have h := J_mul_le ho (isWeakGradient_const hf 0) le_rfl le_rfl
    (ae_of_all _ fun _ => abs_zero.le) (fun _ => ae_of_all _ fun _ => abs_zero.le) hm
  simpa using h
