/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BilateralReviewReplay
import Mathlib.Tactic

open MathlibExt.GameTheory.BilateralReviewReplay

example : award (1 / 2) 1 1=3 / 8 ∧ award (1 / 2) 1 0=5 / 8 := by norm_num [award]
