/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.FixedBlockerOrbit
import Mathlib.Tactic

open MathlibExt.GameTheory.FixedBlockerOrbit

example : step [(1, 1)] 63=55 ∧ step [(2, 2)] 55≠55 := by decide +kernel
