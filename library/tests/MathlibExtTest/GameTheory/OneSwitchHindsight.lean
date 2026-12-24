/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OneSwitchHindsight
import Mathlib.Tactic

open MathlibExt.GameTheory.OneSwitchHindsight

-- The same final tie can hide either a large transient advantage or none.
example : saving 4 4 3 0 = 3 ∧ saving 4 4 2 2 = 0 := by norm_num [saving]
example : saving 8 3 1 2 = 1 := by norm_num [saving]
