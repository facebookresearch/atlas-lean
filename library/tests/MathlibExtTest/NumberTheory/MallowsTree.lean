/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsTree
import Mathlib.Tactic.NormNum

/-! # Tests for the Mallows tree -/

open MetaMathlibExt MallowsLetter

-- The middle gap has odd left numerator, so the mediant goes on the right.
example : mallowsNode [M, L] = ((1, 2), (4, 7)) ∧ mallowsLabel [M, L] = ((6, 11), (5, 9)) := by
  decide

-- The side is part of the unique address, even when comparing different levels.
example (p : List MallowsLetter × Bool)
    (h : natPairToReal (if p.2 then (mallowsLabel p.1).2 else (mallowsLabel p.1).1) =
      ((3 / 5 : ℚ) : ℝ)) : p = ([M], true) := by
  apply (mallowsTree_label_unique_order.1 (3 / 5) (by norm_num) (by norm_num)).unique h
  change natPairToReal (3, 5) = ((3 / 5 : ℚ) : ℝ)
  norm_num [natPairToReal]

example (u : List MallowsLetter) :
    natPairToReal (mallowsLabel (u ++ [L, R])).2 <
      natPairToReal (mallowsLabel (u ++ [M, L])).1 :=
  mallowsTree_label_unique_order.2.2 u [R] [L] L M rfl (by decide)
