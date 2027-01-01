/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.State

open Set MeasureTheory L2Slices
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {d : Data n} {p : ℝ → Slice d} {M : ℝ} (hp : Regular M p) (ht : 0 ≤ d.T) :
    (p d.T).Z.fst - (p 0).Z.fst = ∫ t in 0..d.T, (p t).Y :=
  hp.phase 0 (left_mem_Icc.mpr ht) d.T (right_mem_Icc.mpr ht)
