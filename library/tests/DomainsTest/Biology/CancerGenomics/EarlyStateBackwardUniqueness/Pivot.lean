/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Pivot

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} {w : V Ω} (h : w ∈ graph Ω) (hz : J Ω w.fst = 0) :
    w.fst = 0 := by
  have he := interpolation h
  rw [hz, norm_zero, zero_mul] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
