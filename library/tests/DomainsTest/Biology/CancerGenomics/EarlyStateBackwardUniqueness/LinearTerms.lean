/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.LinearTerms

open MeasureTheory Set
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} {T : ℝ} {v : ℝ → H Ω}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), J Ω (v t) + 0 - J Ω (0 : V Ω).fst = J Ω (v t) := by
  refine balance hv hv (U := fun _ => 0) (memLp_const _) (ae_of_all _ fun _ => (graph Ω).zero_mem)
    (fun w hw θ hθ => ?_)
  simp
