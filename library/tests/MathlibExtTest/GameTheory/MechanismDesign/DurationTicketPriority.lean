/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DurationTicketPriority
import Mathlib.Tactic

open MathlibExt.GameTheory.DurationTicketPriority

example : wait (fun _ : Bool => 1) {true} false=1 := by norm_num [wait, Fintype.sum_bool]
