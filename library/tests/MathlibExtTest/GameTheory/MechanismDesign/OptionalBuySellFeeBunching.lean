/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.OptionalBuySellFeeBunching
import Mathlib.Tactic

open MathlibExt.GameTheory.OptionalBuySellFeeBunching

example : proceeds 0 (1 / 3) (1 / 3)=1 / 9 := by norm_num [proceeds]
