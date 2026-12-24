/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.MidpointReportLossExchange
import Mathlib.Tactic

open MathlibExt.GameTheory.MidpointReportLossExchange

example : loss 1 0 0 (1 / 2)=1 / 8 := by norm_num [loss]
