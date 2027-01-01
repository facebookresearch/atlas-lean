/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ReversalRepair
import Mathlib.Tactic

open MathlibExt.GameTheory.ReversalRepair

example : ¬Balanced (![4, 3, 0] : Fin 3 → ℝ) 4 := by intro h; have t := h 1; norm_num [Fin.rev] at t
