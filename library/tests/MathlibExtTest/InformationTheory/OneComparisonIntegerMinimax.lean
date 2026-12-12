/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OneComparisonIntegerMinimax
import Mathlib.Tactic

open Finset InformationTheory

-- Four thresholds give minimax risk 5/4 among unbiased rules. Any calibrated rule that meets
-- this bound everywhere must report -3/2 on the low answer at the first threshold.
example (lo hi : Fin 4 → ℝ) : let A := fun k (i : Fin 4) => if i.val<k then hi i else lo i
    (∀ k≤4,(∑ i,A k i)=4*(k:ℝ)) → (∀ k≤4,(∑ i,(A k i-k)^2)/4≤5/4) → lo 0= -3/2 := by
  intro A cal bound
  have h := (one_comparison_integer_minimax 3).2 lo hi (by simpa using cal)
  have e := h.2.2.mp (by
    intro k hk; have hb := bound k hk; norm_num [A] at hb ⊢; exact hb)
  have z := congrFun e 0; norm_num at z ⊢; exact z
