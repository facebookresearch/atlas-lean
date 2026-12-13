/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NextSaleLoserCredit
import Mathlib.Tactic

open MathlibExt.GameTheory.NextSaleLoserCredit

example : cash 4 4 6 2 1=7 ∧ cash (7 / 2) 4 6 2 (5 / 4)=17 / 4 := by norm_num [cash]
