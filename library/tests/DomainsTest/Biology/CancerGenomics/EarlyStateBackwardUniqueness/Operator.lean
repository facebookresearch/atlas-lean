/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Operator

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} {χ : ℝ} {Z U S G : V Ω} {Y W R C : H Ω}
    (h : Difference χ Z U S G Y W R C) :
    ‖project Z.fst S.fst‖ ^ 2 ≤ inner ℝ (principal χ Z U S G) (project Z.fst S.fst) :=
  (le_add_of_nonneg_left (by positivity)).trans h.coercive
