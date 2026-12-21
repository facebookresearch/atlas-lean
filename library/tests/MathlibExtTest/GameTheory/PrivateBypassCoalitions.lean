/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrivateBypassCoalitions
import Mathlib.Tactic

open MathlibExt.GameTheory.PrivateBypassCoalitions Finset

-- Three users paying 6, 3, and 2 cannot all improve strictly by splitting a link of cost 6.
example : ¬ Blocks 3 6 (fun i => 6 / ((i : ℝ) + 1)) (range 3) := by
  intro h; have a := h.2.2 2 (by decide); norm_num at a
