/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ConvexGradeRecoding
import Mathlib.Tactic

open MathlibExt.GameTheory.ConvexGradeRecoding

example : lead 2 (fun i => if i=0 then 2 else -1) (fun i => if i=1 then 1 else 0) = 0 := by
  norm_num [lead, Finset.sum_range_succ]
