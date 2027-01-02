/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnknownReaderRejectionPrice
import Mathlib.Tactic

open InformationTheory Set

-- At the critical price, among minimax rules, rejecting one sixth of agreements
-- forces rejection of five sixths of disagreements.
example (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
    let B:=fun h x y : ℝ => 3+((5+6*h)/4-3*h)*x+((7-6*h)/4-3*(1-h))*y
    (∀ h∈Icc (0:ℝ) 1,∀ X∈Icc (0:ℝ) 1,∀ Y∈Icc (0:ℝ) 1,B h (1/6) y-B h X Y≤5/12) ↔ y=5/6 := by
  intro B; have h:=(unknown_reader_rejection_price (1/4) (by constructor <;> norm_num)).2
    (1/6) (by constructor <;> norm_num) y hy
  convert h using 2 <;> norm_num [B]; ring_nf
