/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.TypeI

open MathlibExt.NumberTheory.SquarefreeBinomial

open Finset

example {P M : ℕ} {Q L : ℝ} {z : ℕ → ℂ} (hp : 1 ≤ P) (hl : 1 + Real.log (2 * P) ≤ L)
    (hl' : 1 ≤ L) (hz : FactorCancellation P M Q z) {A : ℕ → ℝ}
    (ha : ∀ x ∈ Icc 1 (2 * P), |A x| ≤ L) (hs : ∀ x, M < x → A x = 0) :
    ‖boxSum P (Icc 1 (2 * P)) A (fun _ => 1) z‖ ≤ L ^ 3 * P / Q ^ 2 :=
  typeI_bound hp hl hz ha hs (fun _ _ => ⟨zero_le_one, hl'⟩) (fun _ => le_rfl)
