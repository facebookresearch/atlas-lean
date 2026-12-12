/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CoalitionMedianWindow
import Mathlib.Tactic

open MathlibExt.GameTheory.CoalitionMedianWindow

example : ∃ g, IsMedian 2 1 (fun i => (i : ℝ)) g (3 / 2) := by
  apply (window 2 1 (by decide) _ (fun _ _ h => by exact_mod_cast h) _).2; norm_num
