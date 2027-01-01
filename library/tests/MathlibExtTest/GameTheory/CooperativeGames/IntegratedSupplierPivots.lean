/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.IntegratedSupplierPivots
import Mathlib.Tactic

example : (∫ u in (0 : ℝ)..1, u ^ 2) = 1 / 3 := by norm_num [integral_pow]
