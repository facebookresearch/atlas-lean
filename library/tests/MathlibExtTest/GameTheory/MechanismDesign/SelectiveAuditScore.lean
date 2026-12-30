/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SelectiveAuditScore
import Mathlib.Tactic

open MathlibExt.GameTheory.SelectiveAuditScore

example : reward (1 / 2) (fun x => x ^ 3 / 6) 1 1 >
    reward (1 / 2) (fun x => x ^ 3 / 6) 1 (1 / 2) := by
  norm_num [reward]
