/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.InteriorBoxes

/-! # A one-sided averaging box can reach its top scale but not zero. -/

open MathlibExt.Analysis.BoxKernel Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example : Fits {x : E 1 | x 0 < 0} 0 1 (fun _ => -2) (fun _ => -1) := by
  intro t ht v hv
  change (0 + t • v : E 1) 0 < 0
  simpa using mul_neg_of_pos_of_neg ht.1 ((hv 0).2.trans_lt (by norm_num))
