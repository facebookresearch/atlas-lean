/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.WeightMixture
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

variable {I : Type} [Fintype I] [DecidableEq I] (r : I → ℕ) [∀ i, Fact (r i).Prime]
    (U : Bool → I → Finset (Fin 2)) (R : ℕ) (h : Fin 2 → ℕ)

example (p n : ℕ) :
    rowWeight r (fun b => if b then 1 else 2) U R 2 h p (2 * n) = 0 := by
  simp [rowWeight]

example (p : ℕ) :
    rowWeight r (fun b => if b then 1 else 2) U R 2 h p 3 =
    (shiftRow r R h (U true) p 3 + 2 * shiftRow r R h (U false) p 3) ^ 2 := by
  norm_num [rowWeight, Fintype.sum_bool]

example (H : ShiftData r R h) (W p n : ℕ) :
    rowWeight r (fun b => if b then 1 else 2) U R W h p n ≤ 9 * (R : ℝ) ^ 4 := by
  have he := rowWeight_le H (a := fun b : Bool => if b then 1 else 2)
    (by intro b; split <;> norm_num) U W p n
  norm_num [Fintype.sum_bool] at he
  exact he
