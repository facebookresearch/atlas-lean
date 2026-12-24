/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BestOfferMiddleBandDeficit
import Mathlib.Tactic

-- Directly price all sixteen ticket pairs in quarter-price units. Replacing the
-- two edges of the middle band by its center keeps its mass, mean and tilt fixed.
private def book (w : List ℕ) :=
  (w.sum,(w.flatMap (fun a => w.map (max a))).sum,(w.filter fun a => 1≤a ∧ a≤3).length)

example : book [0,1,3,4]=(8,46,2) ∧ book [0,2,2,4]=(8,44,2) ∧
    book [0,1,1,4]=(6,36,2) := by decide

-- At the same mean and same better-of-two value, the unseen middle share
-- need not be determined. Here it is zero in one book and one half in the other.
private def audit (w : List ℕ) :=
  (w.sum,(w.flatMap (fun a => w.map (max a))).sum,(w.filter fun a => 4≤a ∧ a≤12).length)

example : audit [0,4,12,16]=(32,184,2) ∧ audit [1,1,15,15]=(32,184,0) := by decide
