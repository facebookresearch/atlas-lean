/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MilestoneRetainageBand
import Mathlib.Tactic

open MathlibExt.GameTheory.PayoffSegmentCertificate (gain)

example : gain 10 8 (1 / 4)=19 / 2 ∧ gain 5 8 (1 / 4)=23 / 4 := by norm_num [gain]
