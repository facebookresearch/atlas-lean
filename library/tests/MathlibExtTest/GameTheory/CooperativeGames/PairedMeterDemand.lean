/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PairedMeterDemand
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedMeterDemand

example : relief 10 4 3 7 = 4 ∧ relief 10 4 7 3 = 0 := by decide
