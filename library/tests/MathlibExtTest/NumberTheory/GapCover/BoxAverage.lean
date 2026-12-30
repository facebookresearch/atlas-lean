/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.BoxAverage
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover
open scoped BigOperators

-- Test the coprimality restriction with an empty family of additional moduli.
example (y : ℕ) :
    |(∑ j ∈ range y, if (j + 1).Coprime 2 then (1 : ℝ) else 0) - y * (1 / 2 : ℝ)| ≤ 4 := by
  let r : Empty → ℕ := Empty.elim
  let : ∀ i, Fact (r i).Prime := fun i => Empty.elim i
  have h := box_average 2 r (by intro i; cases i) (fun i => Empty.elim i) 1 y
    (fun _ _ _ => 1) (fun i => Empty.elim i) (by simp)
  norm_num [pairedMasks, masks, maskProd, show Nat.totient 2 = 1 by decide] at h ⊢
  exact h
