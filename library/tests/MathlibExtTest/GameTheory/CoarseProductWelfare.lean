/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoarseProductWelfare
import Mathlib.Tactic

open MathlibExt.GameTheory.CoarseProductWelfare

example : pay (fun _ _ : Bool => (1 / 4 : ℝ)) (fun i j : Bool => if i && j then 1 else 0) =
    1 / 4 := by
  norm_num [pay, MathlibExt.GameTheory.Matching.ConstrainedPseudoMarket.pairing]
