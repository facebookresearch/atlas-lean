/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlooredBinaryLogScoreFrontier
import Mathlib.Tactic

open Real Set InformationTheory

-- A floor of one third destroys truthfulness even for an exactly fair coin.
example : let F := fun q : ℝ => (1/2)*log (max (1/3) q)+(1-1/2)*log (max (1/3) (1-q))
    ¬∀ q∈Icc (0:ℝ) 1,F q≤F (1/2) := by
  intro F all
  have h := (floored_binary_log_score_frontier (1/3) (1/2) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2 rfl
  have impossible := h.mp all; norm_num at impossible
