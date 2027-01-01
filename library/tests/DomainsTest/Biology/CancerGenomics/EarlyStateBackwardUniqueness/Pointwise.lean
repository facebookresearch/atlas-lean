/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Pointwise

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates Sobolev

example {n : ℕ} {d : Data n} (a b : Slice d) (m p h f g c : ℝ) :
    0 ≤ rate m p h f g c a b := by
  unfold rate
  positivity
