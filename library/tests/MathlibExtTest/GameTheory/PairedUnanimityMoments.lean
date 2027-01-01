/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PairedUnanimityMoments
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedUnanimityMoments MathlibExt.GameTheory.ShapleyValue
open MathlibExt.Combinatorics.SignedMatchingMoment (mean)

example : mean (fun e => marginalVector (unanimity {true}) e true *
    marginalVector (unanimity {false, true}) e true) = 1 / 2 := by
  rw [(joint {true} {false, true} true (by simp) (by simp)).2.1]; norm_num
