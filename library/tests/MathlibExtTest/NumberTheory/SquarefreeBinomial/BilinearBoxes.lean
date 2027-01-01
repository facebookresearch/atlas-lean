/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.BilinearBoxes

open MathlibExt.NumberTheory.SquarefreeBinomial

open Finset

example {P X : ℕ} {z : ℕ → ℂ} {Q : ℝ} (hc : FactorCancellation P (2 * X) Q z)
    (hn : ∀ n, ‖z n‖ ≤ 1) (hq : 0 < Q) (hx : 0 < X) (hX : Q ^ 2 ≤ X) :
    ‖boxSum P (Ico X (2 * X)) (fun _ => 1) (fun _ => 1) z‖ ≤ 4 * 1 ^ 2 * P / Q := by
  apply box_bound hc hn zero_le_one hq hx hX (by exact fun _ h => h)
  · exact fun _ h => mem_Icc.mpr ⟨hx.trans_le (mem_Ico.mp h).1, (mem_Ico.mp h).2.le⟩
  · simp
  · simp
