/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ReserveReplayHistogram
import Mathlib.Tactic

open MathlibExt.GameTheory.ReserveReplayHistogram

example : replay (fun _ : Unit => 7) (fun _ => 4) 5=(1, 5) := by norm_num [replay]
