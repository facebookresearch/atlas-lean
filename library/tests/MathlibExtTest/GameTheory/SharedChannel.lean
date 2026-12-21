/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SharedChannel
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedChannel

-- Even unequal rates can be stable at zero throughput: removing any one still leaves
-- the other two users consuming the full capacity or more.
example : (game 3).IsNash ![(1 : unitInterval), ⟨1/2, by norm_num⟩, ⟨3/4, by norm_num⟩] := by
  apply isNash_iff _ |>.2; right; intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]

-- If one user alone fills the channel, that user can improve; the other users cannot.
example : ¬ (game 2).IsNash ![(1 : unitInterval), 0] := by
  rw [isNash_iff]; rintro (h | h)
  · have hh := h 0; norm_num at hh
  · have hh := h 0; norm_num [Finset.univ_fin2] at hh
