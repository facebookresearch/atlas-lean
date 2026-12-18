/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RandomizedCoinHedge

open InformationTheory Real MeasureTheory ProbabilityTheory Set

-- No randomized hedge at n=3 beats the worst risk attained by mixing with probability 3/4.
example (d : ℝ) (hd : d ∈ Icc 0 1) : 1 / 16 ≤ max (d / 12) ((1 - d) / 4) := by
  have h := randomized_coin_hedge 3 (by decide)
  have b := (h.2.2.2 d hd).1
  rw [h.2.2.1] at b
  norm_num at b ⊢
  exact b
