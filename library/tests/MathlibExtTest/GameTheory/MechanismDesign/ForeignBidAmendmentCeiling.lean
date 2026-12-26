/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ForeignBidAmendmentCeiling
import Mathlib.Tactic

open MathlibExt.GameTheory.ForeignBidAmendmentCeiling

example : protects (1 / 3) (2 / 15) (2 / 3) (2 / 5) 3 := by norm_num [protects]
