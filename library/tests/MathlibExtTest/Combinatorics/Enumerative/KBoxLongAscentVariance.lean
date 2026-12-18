/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KBoxLongAscentVariance
import Mathlib.Tactic.NormNum

open MetaMathlibExt SkewDyckStep

-- The sole path has one long ascent; this is the zero-denominator variance case.
example : skewLongAscents [U, U, D, L] = 1 := by decide

example : (∑ w ∈ kBoxPaths 1 1, (skewLongAscents w : ℚ) ^ 2) /
    (kBoxPaths 1 1).card - ((∑ w ∈ kBoxPaths 1 1, (skewLongAscents w : ℚ)) /
      (kBoxPaths 1 1).card) ^ 2 = 0 := by
  exact (kBoxPaths_longAscents_mean_variance (k := 1) (n := 1) (by decide) (by decide)).2.trans
    (by norm_num)

-- Their two words exhibit one and two long ascents, independently of the moment formula.
example : skewLongAscents [U, U, U, U, D, L, D, U, D, L] = 1 ∧
    skewLongAscents [U, U, U, D, L, D, U, U, D, L] = 2 := by decide

-- For k = 1 and n = 2, the two box paths have one and two long ascents (Table 3).
example : (∑ w ∈ kBoxPaths 1 2, (skewLongAscents w : ℚ)) / (kBoxPaths 1 2).card = 3 / 2 ∧
    (∑ w ∈ kBoxPaths 1 2, (skewLongAscents w : ℚ) ^ 2) / (kBoxPaths 1 2).card -
      ((∑ w ∈ kBoxPaths 1 2, (skewLongAscents w : ℚ)) / (kBoxPaths 1 2).card) ^ 2 = 1 / 4 := by
  have h := kBoxPaths_longAscents_mean_variance (k := 1) (n := 2) (by decide) (by decide)
  exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
