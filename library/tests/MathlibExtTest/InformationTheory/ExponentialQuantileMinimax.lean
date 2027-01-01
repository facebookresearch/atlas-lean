/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialQuantileMinimax
import Mathlib.Tactic

open Real Set InformationTheory

-- For median prediction, using the larger scale’s preferred prediction is
-- strictly worse in maximum regret than the equalizing prediction.
example : let b := (1/2:ℝ); let H := b*(1-log b)
    let A := fun y : ℝ => -2*b*log y+y^2-H
    let B := fun y : ℝ => -2*b*log y+2*y-2*H
    let z := 1-sqrt (1-H)
    max (A z) (B z)<max (A b) (B b) := by
  intro b H A B z
  have bp : b∈Ioo 0 1 := by constructor <;> norm_num [b]
  have h := (exponential_quantile_minimax b bp).2
  have cmp := h.2.2.2.2.2 b bp.1
  exact lt_of_le_of_ne cmp.1 (fun eq => h.1.ne (cmp.2.mp eq))
