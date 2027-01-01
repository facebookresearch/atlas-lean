/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Comparison

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates Sobolev
open Set

example {n : ℕ} {d : Data n} {M P H₀ F G : ℝ} {p q : ℝ → Slice d}
    (h : StandingAssumptions d) (hM : 0 ≤ M) (hP : Control d.P M P) (hh : Control d.h M H₀)
    (hf : Control (deriv d.F) M F) (hg : Control (deriv (deriv d.F)) M G)
    (hp : Regular M p) (hq : Regular M q)
    (hz : ContinuousOn (fun t => ((p t).Z - (q t).Z).fst) (Icc 0 d.T))
    (hs : ContinuousOn (fun t => ((p t).S - (q t).S).fst) (Icc 0 d.T))
    (hTz : (p d.T).Z.fst = (q d.T).Z.fst) (hTs : (p d.T).S.fst = (q d.T).S.fst) :
    (p 0).Z.fst = (q 0).Z.fst ∧ (p 0).S.fst = (q 0).S.fst :=
  compare_paths h hM hP hh hf hg hp hq hz hs hTz hTs 0 (left_mem_Icc.mpr h.T_pos.le)
