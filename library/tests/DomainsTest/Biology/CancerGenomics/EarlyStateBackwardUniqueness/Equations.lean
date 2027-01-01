/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Equations

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} {Z U S : V Ω} {Y W R C G : H Ω}
    (h : Equations 0 Z U S Y W R C G) :
    J Ω G + Z - J Ω Z.fst = J Ω U.fst := by
  simpa using h.2.1
