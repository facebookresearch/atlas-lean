/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PartnershipQuoteRisk
import Mathlib.Tactic

open MathlibExt.GameTheory.PartnershipQuoteRisk

example : loss (1 / 4) 4 8 true = 1 := by norm_num [loss]
