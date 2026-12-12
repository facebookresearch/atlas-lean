/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CyclicScoreFunding
import Mathlib.Tactic

open MathlibExt.Probability.CycleDepartureFlowInversion

example : edgeFlow (fun _ => 6) 1 3 = 5 := by norm_num [edgeFlow]
