/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.MerchantCircuitFloat
import Mathlib.Tactic

open MathlibExt.GameTheory.MerchantCircuitFloat

example : finishes 4 1 0 1 1=(1, 1, 5 / 2) := by norm_num [finishes]
