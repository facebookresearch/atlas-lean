/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BuybackCoordination
import Mathlib.Tactic

open MathlibExt.GameTheory.BuybackCoordination

example : store 7 4 1 5 3 = 3 := by norm_num [store]
