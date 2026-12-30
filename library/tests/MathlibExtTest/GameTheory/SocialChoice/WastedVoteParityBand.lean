/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.WastedVoteParityBand
import Mathlib.Tactic

open MathlibExt.GameTheory.WastedVoteParityBand

example : district true 3 1 = (5, 1) ∧ district false 3 1 = (1, 1) := by decide
