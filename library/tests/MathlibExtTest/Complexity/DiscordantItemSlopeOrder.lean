/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DiscordantItemSlopeOrder
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (a b : ℝ) :
    let u := fun k : Bool => if k then (1:ℝ) else 0
    let d := fun k => (1+exp a)*(1+exp (b+2*u k))
    let O := fun w : Bool → ℝ => (∑ k,w k*(exp a/d k))/(∑ k,w k*(exp (b+2*u k)/d k))
    O (fun k => exp (u k))<O (fun _ => 1) := by
  intro u d O
  have h := discordant_item_slope_order (fun _ : Bool => 1) u exp (by simp)
    (fun k => exp_pos _) exp_strictMono false true (by norm_num [u]) a b 0 2 (by norm_num)
  have z := h.2.mpr (by norm_num); apply sub_neg.mp; simpa [O,d] using z
